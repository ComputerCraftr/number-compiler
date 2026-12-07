// Exact wheel-210 Dirichlet-log count, with a request-owned arithmetic profile.
// No prime labels or rank history are retained by the balanced path.
#ifndef PY_SSIZE_T_CLEAN
#define PY_SSIZE_T_CLEAN
#endif
#include <Python.h> // IWYU pragma: keep
#include <patchlevel.h>
#include <pycapsule.h>
#include <tupleobject.h>
#if PY_VERSION_HEX >= 0x030e0000
#include <refcount.h>
#endif
#include "../native_common/hash_mix.hpp"
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <map>
#include <memory>
#include <new>
#include <numeric>
#include <vector>

#include "hex_window.hpp"
#include "prime_context.hpp"
#include "wordram_band.hpp"

namespace {
struct Profile {
    U cap = 0;
    // Degree-major convolution is written directly into the transposed
    // prefix table. Point coefficients are adjacent prefix differences.
    std::vector<V> pref;
    U rows() const { return pref.size(); }
    void clear() {
        std::vector<V>().swap(pref);
        cap = 0;
    }
    void ensure(U upper, Budget &budget) {
        U need = std::max<U>(16, 4 * root2(upper));
        if (cap >= need) {
            ++budget.s.hits;
            return;
        }
        U next = 16;
        while (next < need)
            next *= 2;
        U rank_count = wheel.rank(next), size = rank_count + 1;
        // Old profile is invalidated before growth. A rejected build never
        // publishes a partial coefficient table.
        budget.release(rows());
        clear();
        budget.reserve(size);
        budget.tick(size);
        std::vector<V> out(size);
        budget.tick(rank_count);
        for (U rank_index = 2; rank_index <= rank_count; ++rank_index)
            out[rank_index][1] = rank_index - 1;
        int max_degree = 1;
        U minimum_product = 11;
        while (minimum_product <= next / 11) {
            minimum_product *= 11;
            ++max_degree;
        }
        for (int degree_index = 2; degree_index <= max_degree; ++degree_index) {
            const auto component = static_cast<std::size_t>(degree_index);
            U last = wheel.rank(next / 11);
            budget.tick(last);
            for (U rank_index = 2; rank_index <= last; ++rank_index) {
                U multiplicity = out[rank_index][component - 1] -
                                 out[rank_index - 1][component - 1];
                if (!multiplicity)
                    continue;
                U factor = wheel.unit(rank_index),
                  end = wheel.rank(next / factor);
                budget.tick(end - 1);
                budget.s.products += end - 1;
                for (U factor_index = 2; factor_index <= end; ++factor_index)
                    out[wheel.rank(factor * wheel.unit(factor_index))]
                       [component] += multiplicity;
            }
            budget.tick(rank_count);
            for (U rank_index = 1; rank_index <= rank_count; ++rank_index)
                out[rank_index][component] += out[rank_index - 1][component];
        }
        pref.swap(out);
        cap = next;
        ++budget.s.builds;
    }
};
// Request-local, bounded two-way table. Both terminal degrees share an
// endpoint slot; signed coefficients and rank/horizon are never part of its
// identity. The fixed wheel and ordinary channel are implicit in the owner.
struct TerminalCache {
    enum Mode { OFF, PAIR_ONLY, JOINT };
    struct Entry {
        U cut = 0, pair = 0, triple_local = 0, tail = 0, mask = 0;
    };
    static_assert(sizeof(Entry) <= sizeof(V));
    int mode = OFF;
    U capacity = 0;
    std::vector<Entry> slots;
    U rows() const { return slots.size(); }
    bool admit(Budget &budget) {
        if (!mode || budget.cache_blocked)
            return false;
        if (!slots.empty())
            return true;
        // Allocate only upon a live terminal demand, leaving room for the
        // current frontier. Work and state limits precede the allocation.
        if (capacity > (budget.state_limit - budget.live) / 2 ||
            capacity > budget.work_limit - budget.s.work) {
            budget.cache_blocked = true;
            return false;
        }
        budget.reserve(capacity);
        budget.tick(capacity);
        slots.resize(capacity);
        return true;
    }
    static void discard(void *owner, Budget &budget) {
        auto &self = *static_cast<TerminalCache *>(owner);
        U row_count = self.rows();
        if (!row_count)
            return;
        std::vector<Entry>().swap(self.slots);
        budget.release(row_count);
        budget.cache_blocked = true;
        ++budget.s.cache_discards;
    }
    Entry &slot(U cut, Budget &budget) {
        // Constant two-entry bucket probe, metered as one bounded operation.
        budget.tick();
        U hash = number_compiler::native::mix64(cut);
        Entry *first_entry = &slots[2 * (hash & ((capacity / 2) - 1))];
        Entry *second_entry = first_entry + 1;
        if (first_entry->cut == cut)
            return *first_entry;
        if (second_entry->cut == cut)
            return *second_entry;
        // Larger cuts have more expensive pair terminals. Protect them
        // against a scan of smaller reciprocal cuts; no correctness depends
        // on the replacement policy.
        return first_entry->cut <= second_entry->cut ? *first_entry
                                                     : *second_entry;
    }
    bool get(U cut, int degree, U &result, Budget &budget, U *tail = nullptr) {
        if ((degree == 3 && mode != JOINT) || !admit(budget))
            return false;
        auto &entry = slot(cut, budget);
        if (entry.cut == cut && (entry.mask & (U(1) << degree))) {
            result = degree == 3 ? entry.triple_local : entry.pair;
            if (tail)
                *tail = entry.tail;
            (degree == 2 ? budget.s.pair_hits : budget.s.triple_hits)++;
            return true;
        }
        (degree == 2 ? budget.s.pair_misses : budget.s.triple_misses)++;
        return false;
    }
    void put(U cut, int degree, U result, Budget &budget, U tail = 0) {
        if (slots.empty() || (degree == 3 && mode != JOINT))
            return;
        auto &entry = slot(cut, budget);
        if (entry.cut > cut)
            return;
        if (entry.cut != cut) {
            if (entry.cut)
                ++budget.s.cache_replacements;
            entry = {};
            entry.cut = cut;
        }
        if (degree == 3) {
            entry.triple_local = result;
            entry.tail = tail;
        } else
            entry.pair = result;
        entry.mask |= U(1) << degree;
        ++budget.s.cache_writes;
    }
};
struct Session {
    Profile profile;
    TerminalCache terminals;
    U rows() const { return profile.rows() + terminals.rows(); }
};

U pair_count(Session &session, U cut, Budget &budget) {
    if (cut <= session.profile.cap) {
        budget.tick();
        return session.profile.pref[wheel.rank(cut)][2];
    }
    U result;
    if (session.terminals.get(cut, 2, result, budget))
        return result;
    U kr = wheel.rank(root2(cut));
    const auto &prefix = session.profile.pref[kr];
    U sum = 0;
    budget.tick(kr - 1);
    budget.s.visits += kr - 1;
    budget.s.pair_probes += kr - 1;
    ++budget.s.pairs;
    for (U rank_index = 2; rank_index <= kr; ++rank_index)
        sum += wheel.base(cut / wheel.unit(rank_index));
    result = 2 * sum - prefix[1] * prefix[1];
    session.terminals.put(cut, 2, result, budget);
    return result;
}

bool zero(const V &coefficients) {
    return std::all_of(coefficients.begin() + 1, coefficients.end(),
                       [](U coefficient) { return !coefficient; });
}

U balanced(Session &session, U A, U B, Budget &b) {
    // A,B are closed-right cuts, i.e. count (A,B].
    if (A == B)
        return 0;
    if (b.stage_limit < 4)
        throw Refusal{STAGES};
    b.tick();
    if (B < 11)
        return Wheel::fixed(B) - Wheel::fixed(A);
    if (wheel.canon(A) == wheel.canon(B))
        return Wheel::fixed(B) - Wheel::fixed(A);
    int degree = 0;
    U scale = 1;
    V minprod{};
    minprod[0] = 1;
    while (minprod[static_cast<std::size_t>(degree)] <= B / 11) {
        if (degree + 1 >= coefficient_slots)
            throw Refusal{INVALID};
        ++degree;
        minprod[static_cast<std::size_t>(degree)] =
            minprod[static_cast<std::size_t>(degree - 1)] * 11;
        scale = std::lcm(scale, U(degree));
    }
    if (scale > UINT64_MAX / B)
        throw Refusal{INVALID};
    session.profile.ensure(B, b);
    const auto &pref = session.profile.pref;
    U cap = session.profile.cap;
    std::map<U, V, std::greater<U>> frontier;
    U acc = 0;
    auto add = [&](U v, const V &c, int maxj) {
        b.tick(); // one bounded vector contraction/merge attempt
        V live{};
        bool any = false;
        for (int j = 1; j <= maxj; ++j)
            if (c[static_cast<std::size_t>(j)] &&
                v >= minprod[static_cast<std::size_t>(j)]) {
                live[static_cast<std::size_t>(j)] =
                    c[static_cast<std::size_t>(j)];
                any = true;
            }
        if (!any)
            return;
        auto it = frontier.find(v);
        if (it == frontier.end()) {
            b.reserve(1);
            frontier.emplace(v, live);
            ++b.s.inserted;
        } else {
            for (int j = 1; j <= maxj; ++j)
                it->second[static_cast<std::size_t>(j)] +=
                    live[static_cast<std::size_t>(j)];
            if (zero(it->second)) {
                frontier.erase(it);
                b.release(1);
                ++b.s.canceled;
            }
        }
    };
    std::array<int, coefficient_slots> mu{};
    mu[1] = 1;
    for (int e = 1; e <= degree; ++e)
        for (int j = 2 * e; j <= degree; j += e) {
            b.tick();
            mu[static_cast<std::size_t>(j)] -= mu[static_cast<std::size_t>(e)];
        }
    for (int e = 1; e <= degree; ++e)
        if (mu[static_cast<std::size_t>(e)])
            for (int side = 0; side < 2; ++side) {
                // Bounded exact integer root search; charge its worst-case
                // comparison count (at most 40 bisections, each at most e
                // multiplications).
                b.tick(e == 1 ? 1U : 40U * static_cast<U>(e));
                U v = wheel.canon(root(side ? A : B, e));
                V c{};
                for (int k = 1; e * k <= degree &&
                                v >= minprod[static_cast<std::size_t>(k)];
                     ++k) {
                    b.tick();
                    int sign = (side ? -1 : 1) *
                               mu[static_cast<std::size_t>(e)] *
                               (k % 2 ? 1 : -1);
                    c[static_cast<std::size_t>(k)] =
                        U(sign) * (scale / U(e * k));
                }
                add(v, c, degree / e);
            }
    while (!frontier.empty()) {
        b.tick();
        auto it = frontier.begin();
        U v = it->first;
        V c = it->second;
        frontier.erase(it);
        b.release(1);
        ++b.s.expanded;
        int kmax = degree;
        while (kmax && !c[static_cast<std::size_t>(kmax)])
            --kmax;
        if (v <= cap) {
            const V &p = pref[wheel.rank(v)];
            b.tick(static_cast<U>(kmax));
            // Small active-degree responses do not justify a full SIMD packet.
            if (kmax < 8) {
                for (int k = 1; k <= kmax; ++k)
                    acc += c[static_cast<std::size_t>(k)] *
                           p[static_cast<std::size_t>(k)];
            } else
                acc += dot16(c, p, wordram_isa(false));
            continue;
        }
        if (c[1])
            acc += c[1] * wheel.base(v);
        if (kmax < 2)
            continue;
        U kr = wheel.rank(root2(v));
        const V &p = pref[kr];
        if (kmax == 2) {
            acc += c[2] * pair_count(session, v, b);
            continue;
        }
        U last = 0;
        V pending{};
        int childmax = (kmax + 1) / 2;
        auto flush = [&]() {
            add(last, pending, childmax);
            pending = {};
        };
        if (kmax == 3) {
            if (session.terminals.mode == TerminalCache::JOINT &&
                session.terminals.admit(b)) {
                U a3 = 0, a2 = 0, tail = 0;
                if (session.terminals.get(v, 3, a3, b, &tail)) {
                    acc += c[3] * a3;
                    if (c[2])
                        acc += c[2] * pair_count(session, v, b);
                    if (tail >= 2) {
                        ++b.s.partial_hits;
                        for (U i = 2; i <= tail; ++i) {
                            b.tick();
                            ++b.s.residual_probes;
                            U u = v / wheel.unit(i);
                            if (u <= cap)
                                acc += c[3] * pref[wheel.rank(u)][2];
                            else {
                                U z = wheel.canon(u);
                                if (z != last) {
                                    flush();
                                    last = z;
                                }
                                pending[2] += c[3];
                            }
                        }
                        flush();
                    }
                    continue;
                }
                bool need2 = c[2] && !session.terminals.get(v, 2, a2, b);
                ++b.s.triples;
                b.tick(2);
                U local = 0, sum2 = 0;
                if (need2)
                    b.s.shared_pair_probes += kr - 1;
                for (U i = 2; i <= kr; ++i) {
                    b.tick(2);
                    ++b.s.visits;
                    ++b.s.triple_probes;
                    b.s.contractions += 2;
                    U u = v / wheel.unit(i), base = wheel.base(u),
                      a = pref[i][2] - pref[i - 1][2];
                    local += a * base;
                    if (need2)
                        sum2 += base;
                    if (u <= cap)
                        local += pref[wheel.rank(u)][2];
                    else {
                        U z = wheel.canon(u);
                        if (z != last) {
                            flush();
                            last = z;
                        }
                        pending[2] += c[3];
                    }
                }
                flush();
                if (need2) {
                    a2 = 2 * sum2 - p[1] * p[1];
                    session.terminals.put(v, 2, a2, b);
                }
                local -= p[1] * p[2];
                acc += c[2] * a2 + c[3] * local;
                // A3 = local + sum of A2 at the high reciprocal cuts.
                // The tail is a geometric cut, not a survival/occurrence
                // count. Its formula remains valid after profile growth.
                U end =
                    last ? wheel.rank(std::min(root2(v), v / (cap + 1))) : 0;
                session.terminals.put(v, 3, local, b, end);
                continue;
            }
            ++b.s.triples;
            b.tick(2);
            acc -= c[2] * p[1] * p[1] + c[3] * p[1] * p[2];
            if (c[2])
                b.s.shared_pair_probes += kr - 1;
            for (U i = 2; i <= kr; ++i) {
                b.tick(2);
                ++b.s.visits;
                ++b.s.triple_probes;
                b.s.contractions += 2;
                U u = v / wheel.unit(i), a2 = pref[i][2] - pref[i - 1][2];
                acc += (2 * c[2] + c[3] * a2) * wheel.base(u);
                if (u <= cap)
                    acc += c[3] * pref[wheel.rank(u)][2];
                else {
                    U z = wheel.canon(u);
                    if (z != last) {
                        flush();
                        last = z;
                    }
                    pending[2] += c[3];
                }
            }
            flush();
            continue;
        }
        std::array<int, coefficient_slots> active{};
        int nactive = 0, minj = coefficient_slots;
        for (int k = 2; k <= kmax; ++k)
            if (c[static_cast<std::size_t>(k)]) {
                b.tick();
                int l = k / 2, h = k - l;
                acc -= c[static_cast<std::size_t>(k)] *
                       p[static_cast<std::size_t>(l)] *
                       p[static_cast<std::size_t>(h)];
                active[static_cast<std::size_t>(nactive++)] = k;
                minj = std::min(minj, l);
            }
        U start = std::max<U>(
            2, wheel.rank(minprod[static_cast<std::size_t>(minj)] - 1) + 1);
        for (U i = start; i <= kr; ++i) {
            b.tick(1U + static_cast<U>(nactive));
            ++b.s.visits;
            b.s.contractions += static_cast<U>(nactive);
            V t{};
            const V &hi = pref[i];
            const V &lo = pref[i - 1];
            // Three-diagonal contraction: all live degrees share this walk.
            for (int z = 0; z < nactive; ++z) {
                int k = active[static_cast<std::size_t>(z)], l = k / 2,
                    h = k - l;
                if (l == h)
                    t[static_cast<std::size_t>(l)] +=
                        2 * c[static_cast<std::size_t>(k)] *
                        (hi[static_cast<std::size_t>(l)] -
                         lo[static_cast<std::size_t>(l)]);
                else {
                    t[static_cast<std::size_t>(h)] +=
                        c[static_cast<std::size_t>(k)] *
                        (hi[static_cast<std::size_t>(l)] -
                         lo[static_cast<std::size_t>(l)]);
                    t[static_cast<std::size_t>(l)] +=
                        c[static_cast<std::size_t>(k)] *
                        (hi[static_cast<std::size_t>(h)] -
                         lo[static_cast<std::size_t>(h)]);
                }
            }
            if (zero(t))
                continue;
            U u = v / wheel.unit(i);
            if (t[1])
                acc += t[1] * wheel.base(u);
            if (u <= cap) {
                const V &q = pref[wheel.rank(u)];
                b.tick(static_cast<U>(childmax - 1));
                for (int j = 2; j <= childmax; ++j)
                    acc += t[static_cast<std::size_t>(j)] *
                           q[static_cast<std::size_t>(j)];
            } else {
                U z = wheel.canon(u);
                if (z != last) {
                    flush();
                    last = z;
                }
                for (int j = 2; j <= childmax; ++j)
                    if (z >= minprod[static_cast<std::size_t>(j)])
                        pending[static_cast<std::size_t>(j)] +=
                            t[static_cast<std::size_t>(j)];
            }
        }
        flush();
    }
    if (acc % scale || acc > scale * (B - A))
        throw Refusal{INVALID};
    U result = acc / scale + Wheel::fixed(B) - Wheel::fixed(A);
    if (result > B - A)
        throw Refusal{INVALID};
    return result;
}

// The narrow hybrid is explicitly a segmented sieve, NOT a basis-free
// quotient. Its scratch is charged separately, and no slots are retained.
U narrow(U lower_cut, U upper_cut, Budget &budget) {
    U root_bound = root2(upper_cut), size = root_bound + 1;
    budget.reserve(size);
    budget.tick(size);
    budget.s.basis_slots += size;
    std::vector<uint8_t> basis(size, 1);
    basis[0] = 0;
    if (root_bound)
        basis[1] = 0;
    std::unique_ptr<U[]> primes;
    U prime_count = 0, capacity = 0;
    for (U prime = 2; prime <= root_bound; ++prime) {
        budget.tick();
        if (!basis[prime])
            continue;
        if (prime_count >= budget.stage_limit)
            throw Refusal{STAGES};
        if (prime_count == capacity) {
            U next = std::min(budget.stage_limit, std::max<U>(1, 2 * capacity));
            budget.reserve(next);
            budget.tick(next + prime_count);
            auto grown = std::make_unique<U[]>(next);
            if (prime_count)
                std::copy_n(primes.get(), prime_count, grown.get());
            primes.swap(grown);
            grown.reset();
            budget.release(capacity);
            capacity = next;
        }
        budget.tick();
        primes[prime_count++] = prime;
        ++budget.s.basis_primes;
        if (prime <= root_bound / prime) {
            U count = (root_bound - prime * prime) / prime + 1;
            budget.tick(count);
            budget.s.marks += count;
            for (U composite = prime * prime; composite <= root_bound;
                 composite += prime)
                basis[composite] = 0;
        }
    }
    U total = 0;
    for (U segment_lower = lower_cut + 1; segment_lower <= upper_cut;) {
        U segment_upper = std::min(upper_cut, segment_lower + 16383),
          segment_width = segment_upper - segment_lower + 1;
        budget.reserve(segment_width);
        budget.tick(segment_width);
        budget.s.candidates += segment_width;
        std::vector<uint8_t> candidates(segment_width, 1);
        if (segment_lower == 1)
            candidates[0] = 0;
        for (U prime_index = 0; prime_index < prime_count; ++prime_index) {
            U prime = primes[prime_index];
            budget.tick();
            if (prime > segment_upper / prime)
                break;
            U first_multiple = std::max(
                prime * prime, ((segment_lower + prime - 1) / prime) * prime);
            if (first_multiple > segment_upper)
                continue;
            U count = (segment_upper - first_multiple) / prime + 1;
            budget.tick(count);
            budget.s.marks += count;
            for (U composite = first_multiple; composite <= segment_upper;
                 composite += prime)
                candidates[composite - segment_lower] = 0;
        }
        budget.tick(segment_width);
        for (auto is_prime : candidates)
            total += is_prime;
        budget.release(segment_width);
        if (segment_upper == upper_cut)
            break;
        segment_lower = segment_upper + 1;
    }
    budget.release(size + capacity);
    return total;
}

void destroy(PyObject *capsule) {
    delete static_cast<Session *>(PyCapsule_GetPointer(capsule, CAPSULE));
}
PyObject *create(PyObject *, PyObject *args) {
    int mode = 0;
    unsigned long long capacity = 0;
    if (!PyArg_ParseTuple(args, "|iK", &mode, &capacity))
        return nullptr;
    if (mode < 0 || mode > 2 ||
        (mode &&
         (capacity < 2 || capacity > 65536 || (capacity & (capacity - 1)))) ||
        (!mode && capacity)) {
        PyErr_SetString(PyExc_ValueError,
                        "invalid terminal cache configuration");
        return nullptr;
    }
    try {
        auto *s = new Session;
        s->terminals.mode = mode;
        s->terminals.capacity = capacity;
        auto *c = PyCapsule_New(s, CAPSULE, destroy);
        if (!c)
            delete s;
        return c;
    } catch (const std::bad_alloc &) {
        return PyErr_NoMemory();
    }
}
PyObject *count(PyObject *, PyObject *args) {
    PyObject *capsule;
    unsigned long long A, B, w, n, t;
    int hybrid;
    if (!PyArg_ParseTuple(args, "OKKKKKp", &capsule, &A, &B, &w, &n, &t,
                          &hybrid))
        return nullptr;
    auto *s = static_cast<Session *>(PyCapsule_GetPointer(capsule, CAPSULE));
    if (!s)
        return nullptr;
    Budget b(w, n, t, s->rows());
    b.optional_owner = &s->terminals;
    b.reclaim = TerminalCache::discard;
    Status status = OK;
    U result = 0;
    bool segment = hybrid && B >= A && B - A <= 32 * std::max<U>(1, root2(B));
    try {
        if (A > B || B > LIMIT || n > 1000000 || b.live > n)
            throw Refusal{INVALID};
        result = segment ? narrow(A, B, b) : balanced(*s, A, B, b);
    } catch (const Refusal &e) {
        status = e.status;
    } catch (const std::bad_alloc &) {
        status = STATES;
    } catch (...) {
        status = INVALID;
    }
    const auto &m = b.s;
    return Py_BuildValue(
        "(iKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKi)", int(status), result, m.work,
        s->rows(), m.peak, m.builds, m.hits, m.products, m.visits,
        m.contractions, m.expanded, m.inserted, m.canceled, m.pairs, m.triples,
        m.candidates, m.basis_slots, m.basis_primes, m.marks, m.pair_probes,
        m.triple_probes, m.pair_hits, m.triple_hits, m.pair_misses,
        m.triple_misses, m.cache_writes, m.cache_replacements,
        m.shared_pair_probes, m.residual_probes, m.partial_hits,
        m.cache_discards, s->terminals.rows(), int(segment));
}
// One already-authenticated physical multiplier and its current histogram.
// The caller charges the complete row before this bounded stack-only action.
PyObject *hex_histogram(PyObject *, PyObject *args) {
    PyObject *factor, *hist;
    if (!PyArg_ParseTuple(args, "OO", &factor, &hist))
        return nullptr;
    if (!PyLong_CheckExact(factor) || !PyTuple_CheckExact(hist) ||
        PyTuple_GET_SIZE(hist) != 16) {
        PyErr_SetString(PyExc_ValueError,
                        "invalid hexadecimal histogram packet");
        return nullptr;
    }
    U p = PyLong_AsUnsignedLongLong(factor);
    if (PyErr_Occurred())
        return nullptr;
    if (p < 1 || p > 0x7fffffffULL) {
        PyErr_SetString(PyExc_ValueError, "unsupported hexadecimal multiplier");
        return nullptr;
    }
    V input{}, output{};
    U total = 0;
    for (Py_ssize_t i = 0; i < 16; ++i) {
        PyObject *item = PyTuple_GET_ITEM(hist, i);
        if (!PyLong_CheckExact(item)) {
            PyErr_SetString(PyExc_ValueError, "invalid hexadecimal histogram");
            return nullptr;
        }
        U n = PyLong_AsUnsignedLongLong(item);
        if (PyErr_Occurred())
            return nullptr;
        if (n > (1ULL << 55) - total) {
            PyErr_SetString(PyExc_ValueError, "unsupported hexadecimal width");
            return nullptr;
        }
        input[static_cast<std::size_t>(i)] = n;
        total += n;
    }
    U carry = 0;
    for (int i = 15; i >= 1; --i) {
        U remaining = input[static_cast<std::size_t>(i)];
        int d = i == 1 ? 11 : i == 11 ? 1 : i;
        U weighted = p * static_cast<U>(d);
        while (remaining) {
            U value = weighted + carry;
            U next = value / 16;
            auto emitted = static_cast<std::size_t>(value % 16);
            if (next == carry) {
                output[emitted] += remaining;
                break;
            }
            ++output[emitted];
            --remaining;
            carry = next;
        }
    }
    while (carry) {
        ++output[static_cast<std::size_t>(carry % 16)];
        carry /= 16;
    }
    PyObject *result = PyTuple_New(16);
    if (!result)
        return nullptr;
    for (Py_ssize_t i = 0; i < 16; ++i) {
        PyObject *item =
            PyLong_FromUnsignedLongLong(output[static_cast<std::size_t>(i)]);
        if (!item) {
            Py_DECREF(result);
            return nullptr;
        }
        PyTuple_SET_ITEM(result, i, item);
    }
    return result;
}
PyMethodDef methods[] = {
    {"create", create, METH_VARARGS, "Create a request-owned profile."},
    {"count", count, METH_VARARGS,
     "Bounded exact closed-right interval count."},
    {"wheel_band", wheel_band_packet, METH_VARARGS,
     "Whole bounded reciprocal wheel band."},
    {"hermite_band", hermite_band_packet, METH_VARARGS,
     "Selected carry-Hermite band contraction."},
    {"hex_histogram", hex_histogram, METH_VARARGS,
     "One bounded swapped hexadecimal histogram."},
    {"hex_window", hex_window::packet, METH_VARARGS,
     "Finite guarded hexadecimal carry window."},
    {nullptr, nullptr, 0, nullptr}};
PyModuleDef module = {PyModuleDef_HEAD_INIT,
                      "_prime_count",
                      nullptr,
                      -1,
                      methods,
                      nullptr,
                      nullptr,
                      nullptr,
                      nullptr};
} // namespace
PyMODINIT_FUNC PyInit__prime_count();
PyMODINIT_FUNC PyInit__prime_count() { return PyModule_Create(&module); }
