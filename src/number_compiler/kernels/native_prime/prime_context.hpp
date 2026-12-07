#ifndef NUMBER_COMPILER_NATIVE_PRIME_CONTEXT_HPP
#define NUMBER_COMPILER_NATIVE_PRIME_CONTEXT_HPP

#include <algorithm>
#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <numeric>

namespace {
using U = unsigned long long;
static_assert(sizeof(U) == 8);
constexpr int coefficient_slots = 16;
constexpr U LIMIT = 1000000000000ULL;
using V = std::array<U, coefficient_slots>;
constexpr const char *CAPSULE = "number_compiler.prime.balanced.v1";
// The unsigned ring is intentional: all signed intermediate coefficients
// are reduced modulo 2^64. scale*upper is checked before lifting the answer.
enum Status : std::uint8_t { OK, WORK, STATES, STAGES, INVALID };
struct Refusal : std::exception {
    explicit Refusal(Status value) noexcept : status(value) {}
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
        if (n > work_limit - s.work) {
            throw Refusal{WORK};
        }
        s.work += n;
    }
    void reserve(U n) {
        if ((live > state_limit || n > state_limit - live) &&
            (reclaim != nullptr)) {
            reclaim(optional_owner, *this);
        }
        if (live > state_limit || n > state_limit - live) {
            throw Refusal{STATES};
        }
        live += n;
        s.peak = std::max(s.peak, live);
    }
    void release(U n) { live -= n; }
};
U root2(U n) {
    U r = static_cast<U>(std::sqrt(static_cast<long double>(n)));
    while (r + 1 <= n / (r + 1)) {
        ++r;
    }
    while ((r != 0U) && r > n / r) {
        --r;
    }
    return r;
}
bool power_le(U a, int k, U n) {
    U p = 1;
    for (int j = 0; j < k; ++j) {
        if ((a != 0U) && p > n / a) {
            return false;
        }
        p *= a;
    }
    return p <= n;
}
U root(U n, int k) {
    if (k == 1 || n <= 1) {
        return n;
    }
    if (k == 2) {
        return root2(n);
    }
    U lo = 1, hi = root2(n) + 1;
    while (lo + 1 < hi) {
        U m = (lo + hi) / 2;
        if (power_le(m, k, n)) {
            lo = m;
        } else {
            hi = m;
        }
    }
    return lo;
}
struct Wheel {
    std::array<U, 210> pref{}, back{};
    std::array<U, 48> units{};
    constexpr Wheel() noexcept {
        U i = 0;
        int last = -1;
        for (int r = 0; r < 210; ++r) {
            if (std::gcd(r, 210) == 1) {
                units[i++] = static_cast<U>(r);
                last = r;
            }
            pref[static_cast<std::size_t>(r)] = i;
            back[static_cast<std::size_t>(r)] = static_cast<U>(r - last);
        }
    }
    U rank(U x) const { return ((x / 210) * 48) + pref[x % 210]; }
    U unit(U i) const { return (((i - 1) / 48) * 210) + units[(i - 1) % 48]; }
    U canon(U x) const {
        U d = back[x % 210];
        return x < d ? 0 : x - d;
    }
    U base(U x) const {
        U k = rank(x);
        return (k != 0U) ? k - 1 : 0;
    }
    static U fixed(U x) {
        return static_cast<U>(x >= 2) + static_cast<U>(x >= 3) +
               static_cast<U>(x >= 5) + static_cast<U>(x >= 7);
    }
};
constexpr Wheel wheel;
} // namespace

#endif
