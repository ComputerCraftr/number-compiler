// Exact wheel-210 Dirichlet-log count, with a request-owned arithmetic profile.
// No prime labels or rank history are retained by the balanced path.
#ifndef PY_SSIZE_T_CLEAN
#define PY_SSIZE_T_CLEAN
#endif
#include "../native_common/hash_mix.hpp"
#include "../native_common/module_init.h"
#include <Python.h>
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
#include "phase_lane.hpp"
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
        while (next < need) {
            next *= 2;
        }
        U rank_count = wheel.rank(next), size = rank_count + 1;
        // Old profile is invalidated before growth. A rejected build never
        // publishes a partial coefficient table.
        budget.release(rows());
        clear();
        budget.reserve(size);
        budget.tick(size);
        std::vector<V> out(size);
        budget.tick(rank_count);
        for (U rank_index = 2; rank_index <= rank_count; ++rank_index) {
            out[rank_index][1] = rank_index - 1;
        }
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
                if (multiplicity == 0U) {
                    continue;
                }
                U factor = wheel.unit(rank_index),
                  end = wheel.rank(next / factor);
                budget.tick(end - 1);
                budget.s.products += end - 1;
                for (U factor_index = 2; factor_index <= end; ++factor_index) {
                    out[wheel.rank(factor * wheel.unit(factor_index))]
                       [component] += multiplicity;
                }
            }
            budget.tick(rank_count);
            for (U rank_index = 1; rank_index <= rank_count; ++rank_index) {
                out[rank_index][component] += out[rank_index - 1][component];
            }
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
    enum Mode : std::uint8_t { OFF, PAIR_ONLY, JOINT };
    struct Entry {
        U cut = 0, pair = 0, triple_local = 0, tail = 0, mask = 0;
    };
    static_assert(sizeof(Entry) <= sizeof(V));
    int mode = OFF;
    U capacity = 0;
    std::vector<Entry> slots;
    U rows() const { return slots.size(); }
    bool admit(Budget &budget) {
        if ((mode == 0) || budget.cache_blocked) {
            return false;
        }
        if (!slots.empty()) {
            return true;
        }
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
        if (row_count == 0U) {
            return;
        }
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
        if (first_entry->cut == cut) {
            return *first_entry;
        }
        if (second_entry->cut == cut) {
            return *second_entry;
        }
        // Larger cuts have more expensive pair terminals. Protect them
        // against a scan of smaller reciprocal cuts; no correctness depends
        // on the replacement policy.
        return first_entry->cut <= second_entry->cut ? *first_entry
                                                     : *second_entry;
    }
    bool get(U cut, unsigned degree, U &result, Budget &budget,
             U *tail = nullptr) {
        if ((degree == 3 && mode != JOINT) || !admit(budget)) {
            return false;
        }
        auto &entry = slot(cut, budget);
        if (entry.cut == cut && ((entry.mask & (U(1) << degree)) != 0U)) {
            result = degree == 3 ? entry.triple_local : entry.pair;
            if (tail != nullptr) {
                *tail = entry.tail;
            }
            (degree == 2 ? budget.s.pair_hits : budget.s.triple_hits)++;
            return true;
        }
        (degree == 2 ? budget.s.pair_misses : budget.s.triple_misses)++;
        return false;
    }
    void put(U cut, unsigned degree, U result, Budget &budget, U tail = 0) {
        if (slots.empty() || (degree == 3 && mode != JOINT)) {
            return;
        }
        auto &entry = slot(cut, budget);
        if (entry.cut > cut) {
            return;
        }
        if (entry.cut != cut) {
            if (entry.cut != 0U) {
                ++budget.s.cache_replacements;
            }
            entry = {};
            entry.cut = cut;
        }
        if (degree == 3) {
            entry.triple_local = result;
            entry.tail = tail;
        } else {
            entry.pair = result;
        }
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
    if (session.terminals.get(cut, 2, result, budget)) {
        return result;
    }
    U kr = wheel.rank(root2(cut));
    const auto &prefix = session.profile.pref[kr];
    U sum = 0;
    budget.tick(kr - 1);
    budget.s.visits += kr - 1;
    budget.s.pair_probes += kr - 1;
    ++budget.s.pairs;
    for (U rank_index = 2; rank_index <= kr; ++rank_index) {
        sum += wheel.base(cut / wheel.unit(rank_index));
    }
    result = (2 * sum) - (prefix[1] * prefix[1]);
    session.terminals.put(cut, 2, result, budget);
    return result;
}

bool zero(const V &coefficients) {
    return std::all_of(coefficients.begin() + 1, coefficients.end(),
                       [](U coefficient) { return !coefficient; });
}

U balanced(Session &session, U lower_cut, U upper_cut, Budget &budget) {
    // The closed-right interval counts (lower_cut, upper_cut].
    if (lower_cut == upper_cut) {
        return 0;
    }
    if (budget.stage_limit < 4) {
        throw Refusal{STAGES};
    }
    budget.tick();
    if (upper_cut < 11) {
        return Wheel::fixed(upper_cut) - Wheel::fixed(lower_cut);
    }
    if (wheel.canon(lower_cut) == wheel.canon(upper_cut)) {
        return Wheel::fixed(upper_cut) - Wheel::fixed(lower_cut);
    }
    int degree = 0;
    U scale = 1;
    V minprod{};
    minprod[0] = 1;
    while (minprod[static_cast<std::size_t>(degree)] <= upper_cut / 11) {
        if (degree + 1 >= coefficient_slots) {
            throw Refusal{INVALID};
        }
        ++degree;
        minprod[static_cast<std::size_t>(degree)] =
            minprod[static_cast<std::size_t>(degree - 1)] * 11;
        scale = std::lcm(scale, U(degree));
    }
    if (scale > UINT64_MAX / upper_cut) {
        throw Refusal{INVALID};
    }
    session.profile.ensure(upper_cut, budget);
    const auto &pref = session.profile.pref;
    U cap = session.profile.cap;
    std::map<U, V, std::greater<U>> frontier;
    U acc = 0;
    auto add = [&](U cut, const V &coefficients, int maxj) {
        budget.tick(); // one bounded vector contraction/merge attempt
        V live{};
        bool any = false;
        for (int component_index = 1; component_index <= maxj;
             ++component_index) {
            if (coefficients[static_cast<std::size_t>(component_index)] &&
                cut >= minprod[static_cast<std::size_t>(component_index)]) {
                live[static_cast<std::size_t>(component_index)] =
                    coefficients[static_cast<std::size_t>(component_index)];
                any = true;
            }
        }
        if (!any) {
            return;
        }
        auto it = frontier.find(cut);
        if (it == frontier.end()) {
            budget.reserve(1);
            frontier.emplace(cut, live);
            ++budget.s.inserted;
        } else {
            for (int component_index = 1; component_index <= maxj;
                 ++component_index) {
                it->second[static_cast<std::size_t>(component_index)] +=
                    live[static_cast<std::size_t>(component_index)];
            }
            if (zero(it->second)) {
                frontier.erase(it);
                budget.release(1);
                ++budget.s.canceled;
            }
        }
    };
    std::array<int, coefficient_slots> mu{};
    mu[1] = 1;
    for (int exponent = 1; exponent <= degree; ++exponent) {
        for (int component_index = 2 * exponent; component_index <= degree;
             component_index += exponent) {
            budget.tick();
            mu[static_cast<std::size_t>(component_index)] -=
                mu[static_cast<std::size_t>(exponent)];
        }
    }
    for (int exponent = 1; exponent <= degree; ++exponent) {
        if (mu[static_cast<std::size_t>(exponent)] != 0) {
            for (int side = 0; side < 2; ++side) {
                // Bounded exact integer root search; charge its worst-case
                // comparison count (at most 40 bisections, each at most
                // exponent multiplications).
                budget.tick(exponent == 1 ? 1U
                                          : 40U * static_cast<U>(exponent));
                U cut = wheel.canon(
                    root((side != 0) ? lower_cut : upper_cut, exponent));
                V coefficients{};
                for (int degree_index = 1;
                     exponent * degree_index <= degree &&
                     cut >= minprod[static_cast<std::size_t>(degree_index)];
                     ++degree_index) {
                    budget.tick();
                    int sign = ((side != 0) ? -1 : 1) *
                               mu[static_cast<std::size_t>(exponent)] *
                               (((degree_index % 2) != 0) ? 1 : -1);
                    coefficients[static_cast<std::size_t>(degree_index)] =
                        U(sign) * (scale / U(exponent * degree_index));
                }
                add(cut, coefficients, degree / exponent);
            }
        }
    }
    while (!frontier.empty()) {
        budget.tick();
        auto it = frontier.begin();
        U cut = it->first;
        V coefficients = it->second;
        frontier.erase(it);
        budget.release(1);
        ++budget.s.expanded;
        int kmax = degree;
        while ((kmax != 0) &&
               (coefficients[static_cast<std::size_t>(kmax)] == 0U)) {
            --kmax;
        }
        if (cut <= cap) {
            const V &prefix = pref[wheel.rank(cut)];
            budget.tick(static_cast<U>(kmax));
            // Small active-degree responses do not justify a full SIMD packet.
            if (kmax < 8) {
                for (int degree_index = 1; degree_index <= kmax;
                     ++degree_index) {
                    acc +=
                        coefficients[static_cast<std::size_t>(degree_index)] *
                        prefix[static_cast<std::size_t>(degree_index)];
                }
            } else {
                acc += dot16(coefficients, prefix, wordram_isa(false));
            }
            continue;
        }
        if (coefficients[1] != 0U) {
            acc += coefficients[1] * wheel.base(cut);
        }
        if (kmax < 2) {
            continue;
        }
        U kr = wheel.rank(root2(cut));
        const V &prefix = pref[kr];
        if (kmax == 2) {
            acc += coefficients[2] * pair_count(session, cut, budget);
            continue;
        }
        U last = 0;
        V pending{};
        int childmax = (kmax + 1) / 2;
        auto flush = [&] {
            add(last, pending, childmax);
            pending = {};
        };
        if (kmax == 3) {
            if (session.terminals.mode == TerminalCache::JOINT &&
                session.terminals.admit(budget)) {
                U a3 = 0, a2 = 0, tail = 0;
                if (session.terminals.get(cut, 3, a3, budget, &tail)) {
                    acc += coefficients[3] * a3;
                    if (coefficients[2] != 0U) {
                        acc +=
                            coefficients[2] * pair_count(session, cut, budget);
                    }
                    if (tail >= 2) {
                        ++budget.s.partial_hits;
                        for (U rank_index = 2; rank_index <= tail;
                             ++rank_index) {
                            budget.tick();
                            ++budget.s.residual_probes;
                            U quotient = cut / wheel.unit(rank_index);
                            if (quotient <= cap) {
                                acc += coefficients[3] *
                                       pref[wheel.rank(quotient)][2];
                            } else {
                                U canonical_cut = wheel.canon(quotient);
                                if (canonical_cut != last) {
                                    flush();
                                    last = canonical_cut;
                                }
                                pending[2] += coefficients[3];
                            }
                        }
                        flush();
                    }
                    continue;
                }
                bool need2 = (coefficients[2] != 0U) &&
                             !session.terminals.get(cut, 2, a2, budget);
                ++budget.s.triples;
                budget.tick(2);
                U local = 0, sum2 = 0;
                if (need2) {
                    budget.s.shared_pair_probes += kr - 1;
                }
                for (U rank_index = 2; rank_index <= kr; ++rank_index) {
                    budget.tick(2);
                    ++budget.s.visits;
                    ++budget.s.triple_probes;
                    budget.s.contractions += 2;
                    U quotient = cut / wheel.unit(rank_index),
                      base = wheel.base(quotient),
                      local_coefficient =
                          pref[rank_index][2] - pref[rank_index - 1][2];
                    local += local_coefficient * base;
                    if (need2) {
                        sum2 += base;
                    }
                    if (quotient <= cap) {
                        local += pref[wheel.rank(quotient)][2];
                    } else {
                        U canonical_cut = wheel.canon(quotient);
                        if (canonical_cut != last) {
                            flush();
                            last = canonical_cut;
                        }
                        pending[2] += coefficients[3];
                    }
                }
                flush();
                if (need2) {
                    a2 = (2 * sum2) - (prefix[1] * prefix[1]);
                    session.terminals.put(cut, 2, a2, budget);
                }
                local -= prefix[1] * prefix[2];
                acc += (coefficients[2] * a2) + (coefficients[3] * local);
                // A3 = local + sum of A2 at the high reciprocal cuts.
                // The tail is a geometric cut, not a survival/occurrence
                // count. Its formula remains valid after profile growth.
                U end = (last != 0U)
                            ? wheel.rank(std::min(root2(cut), cut / (cap + 1)))
                            : 0;
                session.terminals.put(cut, 3, local, budget, end);
                continue;
            }
            ++budget.s.triples;
            budget.tick(2);
            acc -= (coefficients[2] * prefix[1] * prefix[1]) +
                   (coefficients[3] * prefix[1] * prefix[2]);
            if (coefficients[2] != 0U) {
                budget.s.shared_pair_probes += kr - 1;
            }
            for (U rank_index = 2; rank_index <= kr; ++rank_index) {
                budget.tick(2);
                ++budget.s.visits;
                ++budget.s.triple_probes;
                budget.s.contractions += 2;
                U quotient = cut / wheel.unit(rank_index),
                  a2 = pref[rank_index][2] - pref[rank_index - 1][2];
                acc += ((2 * coefficients[2]) + (coefficients[3] * a2)) *
                       wheel.base(quotient);
                if (quotient <= cap) {
                    acc += coefficients[3] * pref[wheel.rank(quotient)][2];
                } else {
                    U canonical_cut = wheel.canon(quotient);
                    if (canonical_cut != last) {
                        flush();
                        last = canonical_cut;
                    }
                    pending[2] += coefficients[3];
                }
            }
            flush();
            continue;
        }
        std::array<int, coefficient_slots> active{};
        int nactive = 0, minj = coefficient_slots;
        for (int degree_index = 2; degree_index <= kmax; ++degree_index) {
            if (coefficients[static_cast<std::size_t>(degree_index)] != 0U) {
                budget.tick();
                int lower_degree = degree_index / 2,
                    upper_degree = degree_index - lower_degree;
                acc -= coefficients[static_cast<std::size_t>(degree_index)] *
                       prefix[static_cast<std::size_t>(lower_degree)] *
                       prefix[static_cast<std::size_t>(upper_degree)];
                active[static_cast<std::size_t>(nactive++)] = degree_index;
                minj = std::min(minj, lower_degree);
            }
        }
        U start = std::max<U>(
            2, wheel.rank(minprod[static_cast<std::size_t>(minj)] - 1) + 1);
        for (U rank_index = start; rank_index <= kr; ++rank_index) {
            budget.tick(1U + static_cast<U>(nactive));
            ++budget.s.visits;
            budget.s.contractions += static_cast<U>(nactive);
            V transfer{};
            const V &hi = pref[rank_index];
            const V &lo = pref[rank_index - 1];
            // Three-diagonal contraction: all live degrees share this walk.
            for (int active_index = 0; active_index < nactive; ++active_index) {
                int degree_index =
                        active[static_cast<std::size_t>(active_index)],
                    lower_degree = degree_index / 2,
                    upper_degree = degree_index - lower_degree;
                if (lower_degree == upper_degree) {
                    transfer[static_cast<std::size_t>(lower_degree)] +=
                        2 *
                        coefficients[static_cast<std::size_t>(degree_index)] *
                        (hi[static_cast<std::size_t>(lower_degree)] -
                         lo[static_cast<std::size_t>(lower_degree)]);
                } else {
                    transfer[static_cast<std::size_t>(upper_degree)] +=
                        coefficients[static_cast<std::size_t>(degree_index)] *
                        (hi[static_cast<std::size_t>(lower_degree)] -
                         lo[static_cast<std::size_t>(lower_degree)]);
                    transfer[static_cast<std::size_t>(lower_degree)] +=
                        coefficients[static_cast<std::size_t>(degree_index)] *
                        (hi[static_cast<std::size_t>(upper_degree)] -
                         lo[static_cast<std::size_t>(upper_degree)]);
                }
            }
            if (zero(transfer)) {
                continue;
            }
            U quotient = cut / wheel.unit(rank_index);
            if (transfer[1] != 0U) {
                acc += transfer[1] * wheel.base(quotient);
            }
            if (quotient <= cap) {
                const V &child_prefix = pref[wheel.rank(quotient)];
                budget.tick(static_cast<U>(childmax - 1));
                for (int component_index = 2; component_index <= childmax;
                     ++component_index) {
                    acc +=
                        transfer[static_cast<std::size_t>(component_index)] *
                        child_prefix[static_cast<std::size_t>(component_index)];
                }
            } else {
                U canonical_cut = wheel.canon(quotient);
                if (canonical_cut != last) {
                    flush();
                    last = canonical_cut;
                }
                for (int component_index = 2; component_index <= childmax;
                     ++component_index) {
                    if (canonical_cut >=
                        minprod[static_cast<std::size_t>(component_index)]) {
                        pending[static_cast<std::size_t>(component_index)] +=
                            transfer[static_cast<std::size_t>(component_index)];
                    }
                }
            }
        }
        flush();
    }
    if (((acc % scale) != 0U) || acc > scale * (upper_cut - lower_cut)) {
        throw Refusal{INVALID};
    }
    U result =
        (acc / scale) + Wheel::fixed(upper_cut) - Wheel::fixed(lower_cut);
    if (result > upper_cut - lower_cut) {
        throw Refusal{INVALID};
    }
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
    if (root_bound != 0U) {
        basis[1] = 0;
    }
    std::unique_ptr<U[]> primes;
    U prime_count = 0, capacity = 0;
    for (U prime = 2; prime <= root_bound; ++prime) {
        budget.tick();
        if (basis[prime] == 0U) {
            continue;
        }
        if (prime_count >= budget.stage_limit) {
            throw Refusal{STAGES};
        }
        if (prime_count == capacity) {
            U next = std::min(budget.stage_limit, std::max<U>(1, 2 * capacity));
            budget.reserve(next);
            budget.tick(next + prime_count);
            auto grown = std::make_unique<U[]>(next);
            if (prime_count != 0U) {
                std::copy_n(primes.get(), prime_count, grown.get());
            }
            primes.swap(grown);
            grown.reset();
            budget.release(capacity);
            capacity = next;
        }
        budget.tick();
        primes[prime_count++] = prime;
        ++budget.s.basis_primes;
        if (prime <= root_bound / prime) {
            U count = ((root_bound - (prime * prime)) / prime) + 1;
            budget.tick(count);
            budget.s.marks += count;
            for (U composite = prime * prime; composite <= root_bound;
                 composite += prime) {
                basis[composite] = 0;
            }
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
        if (segment_lower == 1) {
            candidates[0] = 0;
        }
        for (U prime_index = 0; prime_index < prime_count; ++prime_index) {
            U prime = primes[prime_index];
            budget.tick();
            if (prime > segment_upper / prime) {
                break;
            }
            U first_multiple = std::max(
                prime * prime, ((segment_lower + prime - 1) / prime) * prime);
            if (first_multiple > segment_upper) {
                continue;
            }
            U count = ((segment_upper - first_multiple) / prime) + 1;
            budget.tick(count);
            budget.s.marks += count;
            for (U composite = first_multiple; composite <= segment_upper;
                 composite += prime) {
                candidates[composite - segment_lower] = 0;
            }
        }
        budget.tick(segment_width);
        for (auto is_prime : candidates) {
            total += is_prime;
        }
        budget.release(segment_width);
        if (segment_upper == upper_cut) {
            break;
        }
        segment_lower = segment_upper + 1;
    }
    budget.release(size + capacity);
    return total;
}

void destroy(PyObject *capsule) {
    delete static_cast<Session *>(PyCapsule_GetPointer(capsule, CAPSULE));
}
PyObject *create([[maybe_unused]] PyObject *module, PyObject *args) {
    int mode = 0;
    unsigned long long capacity = 0;
    if (PyArg_ParseTuple(args, "|iK", &mode, &capacity) == 0) {
        return nullptr;
    }
    if (mode < 0 || mode > 2 ||
        ((mode != 0) && (capacity < 2 || capacity > 65536 ||
                         ((capacity & (capacity - 1)) != 0U))) ||
        ((mode == 0) && (capacity != 0U))) {
        PyErr_SetString(PyExc_ValueError,
                        "invalid terminal cache configuration");
        return nullptr;
    }
    try {
        auto *session = new Session;
        session->terminals.mode = mode;
        session->terminals.capacity = capacity;
        auto *capsule = PyCapsule_New(session, CAPSULE, destroy);
        if (capsule == nullptr) {
            delete session;
        }
        return capsule;
    } catch (const std::bad_alloc &) {
        return PyErr_NoMemory();
    }
}
PyObject *count([[maybe_unused]] PyObject *module, PyObject *args) {
    PyObject *capsule;
    unsigned long long lower_cut, upper_cut, work_limit, state_limit,
        stage_limit;
    int hybrid;
    if (PyArg_ParseTuple(args, "OKKKKKp", &capsule, &lower_cut, &upper_cut,
                         &work_limit, &state_limit, &stage_limit,
                         &hybrid) == 0) {
        return nullptr;
    }
    auto *session =
        static_cast<Session *>(PyCapsule_GetPointer(capsule, CAPSULE));
    if (session == nullptr) {
        return nullptr;
    }
    Budget budget(work_limit, state_limit, stage_limit, session->rows());
    budget.optional_owner = &session->terminals;
    budget.reclaim = TerminalCache::discard;
    Status status = OK;
    U result = 0;
    bool segment =
        (hybrid != 0) && upper_cut >= lower_cut &&
        upper_cut - lower_cut <= 32 * std::max<U>(1, root2(upper_cut));
    try {
        if (lower_cut > upper_cut || upper_cut > LIMIT ||
            state_limit > 1000000 || budget.live > state_limit) {
            throw Refusal{INVALID};
        }
        result = segment ? narrow(lower_cut, upper_cut, budget)
                         : balanced(*session, lower_cut, upper_cut, budget);
    } catch (const Refusal &error) {
        status = error.status;
    } catch (const std::bad_alloc &) {
        status = STATES;
    } catch (...) {
        status = INVALID;
    }
    const auto &metrics = budget.s;
    return Py_BuildValue(
        "(iKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKi)", int(status), result,
        metrics.work, session->rows(), metrics.peak, metrics.builds,
        metrics.hits, metrics.products, metrics.visits, metrics.contractions,
        metrics.expanded, metrics.inserted, metrics.canceled, metrics.pairs,
        metrics.triples, metrics.candidates, metrics.basis_slots,
        metrics.basis_primes, metrics.marks, metrics.pair_probes,
        metrics.triple_probes, metrics.pair_hits, metrics.triple_hits,
        metrics.pair_misses, metrics.triple_misses, metrics.cache_writes,
        metrics.cache_replacements, metrics.shared_pair_probes,
        metrics.residual_probes, metrics.partial_hits, metrics.cache_discards,
        session->terminals.rows(), int(segment));
}
// One already-authenticated physical multiplier and its current histogram.
// The caller charges the complete row before this bounded stack-only action.
PyObject *hex_histogram([[maybe_unused]] PyObject *module, PyObject *args) {
    PyObject *factor, *hist;
    if (PyArg_ParseTuple(args, "OO", &factor, &hist) == 0) {
        return nullptr;
    }
    if (!PyLong_CheckExact(factor) || !PyTuple_CheckExact(hist) ||
        PyTuple_GET_SIZE(hist) != 16) {
        PyErr_SetString(PyExc_ValueError,
                        "invalid hexadecimal histogram packet");
        return nullptr;
    }
    U multiplier = PyLong_AsUnsignedLongLong(factor);
    if (PyErr_Occurred() != nullptr) {
        return nullptr;
    }
    if (multiplier < 1 || multiplier > 0x7fffffffULL) {
        PyErr_SetString(PyExc_ValueError, "unsupported hexadecimal multiplier");
        return nullptr;
    }
    V input{}, output{};
    U total = 0;
    for (Py_ssize_t index = 0; index < 16; ++index) {
        PyObject *item = PyTuple_GET_ITEM(hist, index);
        if (!PyLong_CheckExact(item)) {
            PyErr_SetString(PyExc_ValueError, "invalid hexadecimal histogram");
            return nullptr;
        }
        U count = PyLong_AsUnsignedLongLong(item);
        if (PyErr_Occurred() != nullptr) {
            return nullptr;
        }
        if (count > (1ULL << 55U) - total) {
            PyErr_SetString(PyExc_ValueError, "unsupported hexadecimal width");
            return nullptr;
        }
        input[static_cast<std::size_t>(index)] = count;
        total += count;
    }
    U carry = 0;
    for (int index = 15; index >= 1; --index) {
        U remaining = input[static_cast<std::size_t>(index)];
        int digit = index;
        if (index == 1) {
            digit = 11;
        } else if (index == 11) {
            digit = 1;
        }
        U weighted = multiplier * static_cast<U>(digit);
        while (remaining != 0U) {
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
    while (carry != 0U) {
        ++output[static_cast<std::size_t>(carry % 16)];
        carry /= 16;
    }
    PyObject *result = PyTuple_New(16);
    if (result == nullptr) {
        return nullptr;
    }
    for (Py_ssize_t index = 0; index < 16; ++index) {
        PyObject *item = PyLong_FromUnsignedLongLong(
            output[static_cast<std::size_t>(index)]);
        if (item == nullptr) {
            Py_DECREF(result);
            return nullptr;
        }
        PyTuple_SET_ITEM(result, index, item);
    }
    return result;
}
PyMethodDef methods[] = {
    {
        "phase_lane_batch",
        phase_lane::batch,
        METH_VARARGS,
        "Bounded consecutive phase lane.",
    },
    {"create", create, METH_VARARGS, "Create a request-owned profile."},
    {
        "count",
        count,
        METH_VARARGS,
        "Bounded exact closed-right interval count.",
    },
    {
        "wheel_band",
        wheel_band_packet,
        METH_VARARGS,
        "Whole bounded reciprocal wheel band.",
    },
    {
        "hermite_band",
        hermite_band_packet,
        METH_VARARGS,
        "Selected carry-Hermite band contraction.",
    },
    {
        "hex_histogram",
        hex_histogram,
        METH_VARARGS,
        "One bounded swapped hexadecimal histogram.",
    },
    {
        "hex_window",
        hex_window::packet,
        METH_VARARGS,
        "Finite guarded hexadecimal carry window.",
    },
    {nullptr, nullptr, 0, nullptr},
};
PyModuleDef module = {
    PyModuleDef_HEAD_INIT,
    "_prime_count",
    nullptr,
    -1,
    methods,
    nullptr,
    nullptr,
    nullptr,
    nullptr,
};
} // namespace
extern "C" PyObject *number_compiler_prime_module_create() {
    return PyModule_Create(&module);
}
