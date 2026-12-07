// Exact wheel-210 Dirichlet-log count, with a request-owned arithmetic profile.
// No prime labels or rank history are retained by the balanced path.
#ifndef PY_SSIZE_T_CLEAN
#define PY_SSIZE_T_CLEAN
#endif
#include "../native_common/hash_mix.hpp"
#include <Python.h>
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <map>
#include <memory>
#include <numeric>
#include <stdexcept>
#include <unordered_map>
#include <vector>
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
#include <immintrin.h>
#endif
#if defined(__aarch64__) && (defined(__GNUC__) || defined(__clang__))
#include <arm_neon.h>
#endif

namespace {
using U = unsigned long long;
static_assert(sizeof(U) == 8);
constexpr int N = 16;
constexpr U LIMIT = 1000000000000ULL;
using V = std::array<U, N>;
constexpr const char *CAPSULE = "number_compiler.prime.balanced.v1";
// The unsigned ring is intentional: all signed intermediate coefficients
// are reduced modulo 2^64. scale*upper is checked before lifting the answer.
enum Status { OK, WORK, STATES, STAGES, INVALID };
struct Refusal {
    Status status;
};
struct Stats {
    U work = 0, peak = 0, builds = 0, hits = 0, products = 0, visits = 0,
      contractions = 0, expanded = 0, inserted = 0, canceled = 0, pairs = 0,
      triples = 0, candidates = 0, basis_slots = 0, basis_primes = 0, marks = 0,
      pair_probes = 0, triple_probes = 0, pair_hits = 0, triple_hits = 0,
      pair_misses = 0, triple_misses = 0, cache_writes = 0,
      cache_replacements = 0, shared_pair_probes = 0, residual_probes = 0,
      partial_hits = 0, cache_discards = 0;
};
struct Budget {
    U work_limit, state_limit, stage_limit, live;
    Stats s;
    void *optional_owner = nullptr;
    void (*reclaim)(void *, Budget &) = nullptr;
    bool cache_blocked = false;
    Budget(U w, U n, U t, U held)
        : work_limit(w), state_limit(n), stage_limit(t), live(held) {
        s.peak = held;
    }
    void tick(U n = 1) {
        if (n > work_limit - s.work)
            throw Refusal{WORK};
        s.work += n;
    }
    void reserve(U n) {
        if ((live > state_limit || n > state_limit - live) && reclaim)
            reclaim(optional_owner, *this);
        if (live > state_limit || n > state_limit - live)
            throw Refusal{STATES};
        live += n;
        s.peak = std::max(s.peak, live);
    }
    void release(U n) { live -= n; }
};
U root2(U n) {
    U r = static_cast<U>(std::sqrt(static_cast<long double>(n)));
    while (r + 1 <= n / (r + 1))
        ++r;
    while (r && r > n / r)
        --r;
    return r;
}
bool power_le(U a, int k, U n) {
    U p = 1;
    for (int j = 0; j < k; ++j) {
        if (a && p > n / a)
            return false;
        p *= a;
    }
    return p <= n;
}
U root(U n, int k) {
    if (k == 1 || n <= 1)
        return n;
    if (k == 2)
        return root2(n);
    U lo = 1, hi = root2(n) + 1;
    while (lo + 1 < hi) {
        U m = (lo + hi) / 2;
        if (power_le(m, k, n))
            lo = m;
        else
            hi = m;
    }
    return lo;
}
struct Wheel {
    std::array<U, 210> pref{}, back{};
    std::array<U, 48> units{};
    Wheel() {
        U i = 0;
        int last = -1;
        for (int r = 0; r < 210; ++r) {
            if (std::gcd(r, 210) == 1) {
                units[i++] = r;
                last = r;
            }
            pref[r] = i;
            back[r] = r - last;
        }
    }
    U rank(U x) const { return (x / 210) * 48 + pref[x % 210]; }
    U unit(U i) const { return ((i - 1) / 48) * 210 + units[(i - 1) % 48]; }
    U canon(U x) const {
        U d = back[x % 210];
        return x < d ? 0 : x - d;
    }
    U base(U x) const {
        U k = rank(x);
        return k ? k - 1 : 0;
    }
    static U fixed(U x) { return (x >= 2) + (x >= 3) + (x >= 5) + (x >= 7); }
};
const Wheel wheel;
#include "wordram_band.hpp"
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
    void ensure(U upper, Budget &b) {
        U need = std::max<U>(16, 4 * root2(upper));
        if (cap >= need) {
            ++b.s.hits;
            return;
        }
        U next = 16;
        while (next < need)
            next *= 2;
        U k = wheel.rank(next), size = k + 1;
        // Old profile is invalidated before growth. A rejected build never
        // publishes a partial coefficient table.
        b.release(rows());
        clear();
        b.reserve(size);
        b.tick(size);
        std::vector<V> out(size);
        b.tick(k);
        for (U i = 2; i <= k; ++i)
            out[i][1] = i - 1;
        int d = 1;
        U min = 11;
        while (min <= next / 11) {
            min *= 11;
            ++d;
        }
        for (int j = 2; j <= d; ++j) {
            U last = wheel.rank(next / 11);
            b.tick(last);
            for (U i = 2; i <= last; ++i) {
                U m = out[i][j - 1] - out[i - 1][j - 1];
                if (!m)
                    continue;
                U a = wheel.unit(i), end = wheel.rank(next / a);
                b.tick(end - 1);
                b.s.products += end - 1;
                for (U t = 2; t <= end; ++t)
                    out[wheel.rank(a * wheel.unit(t))][j] += m;
            }
            b.tick(k);
            for (U i = 1; i <= k; ++i)
                out[i][j] += out[i - 1][j];
        }
        pref.swap(out);
        cap = next;
        ++b.s.builds;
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
    bool admit(Budget &b) {
        if (!mode || b.cache_blocked)
            return false;
        if (!slots.empty())
            return true;
        // Allocate only upon a live terminal demand, leaving room for the
        // current frontier. Work and state limits precede the allocation.
        if (capacity > (b.state_limit - b.live) / 2 ||
            capacity > b.work_limit - b.s.work) {
            b.cache_blocked = true;
            return false;
        }
        b.reserve(capacity);
        b.tick(capacity);
        slots.resize(capacity);
        return true;
    }
    static void discard(void *owner, Budget &b) {
        auto &self = *static_cast<TerminalCache *>(owner);
        U n = self.rows();
        if (!n)
            return;
        std::vector<Entry>().swap(self.slots);
        b.release(n);
        b.cache_blocked = true;
        ++b.s.cache_discards;
    }
    Entry &slot(U v, Budget &b) {
        // Constant two-entry bucket probe, metered as one bounded operation.
        b.tick();
        U h = number_compiler::native::mix64(v);
        Entry *x = &slots[2 * (h & ((capacity / 2) - 1))];
        Entry *y = x + 1;
        if (x->cut == v)
            return *x;
        if (y->cut == v)
            return *y;
        // Larger cuts have more expensive pair terminals. Protect them
        // against a scan of smaller reciprocal cuts; no correctness depends
        // on the replacement policy.
        return x->cut <= y->cut ? *x : *y;
    }
    bool get(U v, int degree, U &result, Budget &b, U *tail = nullptr) {
        if ((degree == 3 && mode != JOINT) || !admit(b))
            return false;
        auto &e = slot(v, b);
        if (e.cut == v && (e.mask & (U(1) << degree))) {
            result = degree == 3 ? e.triple_local : e.pair;
            if (tail)
                *tail = e.tail;
            (degree == 2 ? b.s.pair_hits : b.s.triple_hits)++;
            return true;
        }
        (degree == 2 ? b.s.pair_misses : b.s.triple_misses)++;
        return false;
    }
    void put(U v, int degree, U result, Budget &b, U tail = 0) {
        if (slots.empty() || (degree == 3 && mode != JOINT))
            return;
        auto &e = slot(v, b);
        if (e.cut > v)
            return;
        if (e.cut != v) {
            if (e.cut)
                ++b.s.cache_replacements;
            e = {};
            e.cut = v;
        }
        if (degree == 3) {
            e.triple_local = result;
            e.tail = tail;
        } else
            e.pair = result;
        e.mask |= U(1) << degree;
        ++b.s.cache_writes;
    }
};
struct Session {
    Profile profile;
    TerminalCache terminals;
    U rows() const { return profile.rows() + terminals.rows(); }
};

U pair_count(Session &s, U v, Budget &b) {
    if (v <= s.profile.cap) {
        b.tick();
        return s.profile.pref[wheel.rank(v)][2];
    }
    U result;
    if (s.terminals.get(v, 2, result, b))
        return result;
    U kr = wheel.rank(root2(v));
    const auto &p = s.profile.pref[kr];
    U sum = 0;
    b.tick(kr - 1);
    b.s.visits += kr - 1;
    b.s.pair_probes += kr - 1;
    ++b.s.pairs;
    for (U i = 2; i <= kr; ++i)
        sum += wheel.base(v / wheel.unit(i));
    result = 2 * sum - p[1] * p[1];
    s.terminals.put(v, 2, result, b);
    return result;
}

bool zero(const V &a) {
    return std::all_of(a.begin() + 1, a.end(), [](U v) { return !v; });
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
    while (minprod[degree] <= B / 11) {
        if (degree + 1 >= N)
            throw Refusal{INVALID};
        ++degree;
        minprod[degree] = minprod[degree - 1] * 11;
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
            if (c[j] && v >= minprod[j]) {
                live[j] = c[j];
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
                it->second[j] += live[j];
            if (zero(it->second)) {
                frontier.erase(it);
                b.release(1);
                ++b.s.canceled;
            }
        }
    };
    std::array<int, N> mu{};
    mu[1] = 1;
    for (int e = 1; e <= degree; ++e)
        for (int j = 2 * e; j <= degree; j += e) {
            b.tick();
            mu[j] -= mu[e];
        }
    for (int e = 1; e <= degree; ++e)
        if (mu[e])
            for (int side = 0; side < 2; ++side) {
                // Bounded exact integer root search; charge its worst-case
                // comparison count (at most 40 bisections, each at most e
                // multiplications).
                b.tick(e == 1 ? 1 : 40 * e);
                U v = wheel.canon(root(side ? A : B, e));
                V c{};
                for (int k = 1; e * k <= degree && v >= minprod[k]; ++k) {
                    b.tick();
                    int sign = (side ? -1 : 1) * mu[e] * (k % 2 ? 1 : -1);
                    c[k] = U(sign) * (scale / U(e * k));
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
        while (kmax && !c[kmax])
            --kmax;
        if (v <= cap) {
            const V &p = pref[wheel.rank(v)];
            b.tick(kmax);
            // Small active-degree responses do not justify a full SIMD packet.
            if (kmax < 8) {
                for (int k = 1; k <= kmax; ++k)
                    acc += c[k] * p[k];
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
        std::array<int, N> active{};
        int nactive = 0, minj = N;
        for (int k = 2; k <= kmax; ++k)
            if (c[k]) {
                b.tick();
                int l = k / 2, h = k - l;
                acc -= c[k] * p[l] * p[h];
                active[nactive++] = k;
                minj = std::min(minj, l);
            }
        U start = std::max<U>(2, wheel.rank(minprod[minj] - 1) + 1);
        for (U i = start; i <= kr; ++i) {
            b.tick(1 + nactive);
            ++b.s.visits;
            b.s.contractions += nactive;
            V t{};
            const V &hi = pref[i];
            const V &lo = pref[i - 1];
            // Three-diagonal contraction: all live degrees share this walk.
            for (int z = 0; z < nactive; ++z) {
                int k = active[z], l = k / 2, h = k - l;
                if (l == h)
                    t[l] += 2 * c[k] * (hi[l] - lo[l]);
                else {
                    t[h] += c[k] * (hi[l] - lo[l]);
                    t[l] += c[k] * (hi[h] - lo[h]);
                }
            }
            if (zero(t))
                continue;
            U u = v / wheel.unit(i);
            if (t[1])
                acc += t[1] * wheel.base(u);
            if (u <= cap) {
                const V &q = pref[wheel.rank(u)];
                b.tick(childmax - 1);
                for (int j = 2; j <= childmax; ++j)
                    acc += t[j] * q[j];
            } else {
                U z = wheel.canon(u);
                if (z != last) {
                    flush();
                    last = z;
                }
                for (int j = 2; j <= childmax; ++j)
                    if (z >= minprod[j])
                        pending[j] += t[j];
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
U narrow(U A, U B, Budget &b) {
    U r = root2(B), size = r + 1;
    b.reserve(size);
    b.tick(size);
    b.s.basis_slots += size;
    std::vector<uint8_t> basis(size, 1);
    basis[0] = 0;
    if (r)
        basis[1] = 0;
    std::unique_ptr<U[]> primes;
    U prime_count = 0, capacity = 0;
    for (U p = 2; p <= r; ++p) {
        b.tick();
        if (!basis[p])
            continue;
        if (prime_count >= b.stage_limit)
            throw Refusal{STAGES};
        if (prime_count == capacity) {
            U next = std::min(b.stage_limit, std::max<U>(1, 2 * capacity));
            b.reserve(next);
            b.tick(next + prime_count);
            auto grown = std::make_unique<U[]>(next);
            if (prime_count)
                std::copy_n(primes.get(), prime_count, grown.get());
            primes.swap(grown);
            grown.reset();
            b.release(capacity);
            capacity = next;
        }
        b.tick();
        primes[prime_count++] = p;
        ++b.s.basis_primes;
        if (p <= r / p) {
            U count = (r - p * p) / p + 1;
            b.tick(count);
            b.s.marks += count;
            for (U j = p * p; j <= r; j += p)
                basis[j] = 0;
        }
    }
    U total = 0;
    for (U l = A + 1; l <= B;) {
        U h = std::min(B, l + 16383), n = h - l + 1;
        b.reserve(n);
        b.tick(n);
        b.s.candidates += n;
        std::vector<uint8_t> s(n, 1);
        if (l == 1)
            s[0] = 0;
        for (U i = 0; i < prime_count; ++i) {
            U p = primes[i];
            b.tick();
            if (p > h / p)
                break;
            U z = std::max(p * p, ((l + p - 1) / p) * p);
            if (z > h)
                continue;
            U count = (h - z) / p + 1;
            b.tick(count);
            b.s.marks += count;
            for (U j = z; j <= h; j += p)
                s[j - l] = 0;
        }
        b.tick(n);
        for (auto x : s)
            total += x;
        b.release(n);
        if (h == B)
            break;
        l = h + 1;
    }
    b.release(size + capacity);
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
#include "hex_window.hpp"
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
PyModuleDef module = {PyModuleDef_HEAD_INIT, "_prime_count", nullptr, -1,
                      methods};
} // namespace
PyMODINIT_FUNC PyInit__prime_count() { return PyModule_Create(&module); }
