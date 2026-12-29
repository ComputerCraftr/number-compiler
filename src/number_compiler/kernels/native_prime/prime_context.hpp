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
constexpr std::size_t unsigned_word_bytes = 8;
static_assert(sizeof(U) == unsigned_word_bytes);
constexpr int coefficient_slots = 16;
constexpr int wheel_modulus = 210;
constexpr int wheel_unit_count = 48;
constexpr int wheel_prime_five = 5;
constexpr int wheel_prime_seven = 7;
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
struct BudgetLimits {
    U work;
    U states;
    U stages;
};
struct Budget {
    U work_limit, state_limit, stage_limit, live;
    Stats s;
    void *optional_owner = nullptr;
    void (*reclaim)(void *, Budget &) = nullptr;
    bool cache_blocked = false;
    Budget(BudgetLimits limits, U held)
        : work_limit(limits.work), state_limit(limits.states),
          stage_limit(limits.stages), live(held) {
        s.peak = held;
    }
    void tick(U amount = 1) {
        if (amount > work_limit - s.work) {
            throw Refusal{WORK};
        }
        s.work += amount;
    }
    void reserve(U amount) {
        if ((live > state_limit || amount > state_limit - live) &&
            (reclaim != nullptr)) {
            reclaim(optional_owner, *this);
        }
        if (live > state_limit || amount > state_limit - live) {
            throw Refusal{STATES};
        }
        live += amount;
        s.peak = std::max(s.peak, live);
    }
    void release(U amount) { live -= amount; }
};
U root2(U value) {
    U candidate = static_cast<U>(std::sqrt(static_cast<long double>(value)));
    while (candidate + 1 <= value / (candidate + 1)) {
        ++candidate;
    }
    while ((candidate != 0U) && candidate > value / candidate) {
        --candidate;
    }
    return candidate;
}
struct PowerBound {
    int exponent;
    U limit;
};
bool power_le(U base, PowerBound bound) {
    U product = 1;
    for (int index = 0; index < bound.exponent; ++index) {
        if ((base != 0U) && product > bound.limit / base) {
            return false;
        }
        product *= base;
    }
    return product <= bound.limit;
}
U root(U value, int exponent) {
    if (exponent == 1 || value <= 1) {
        return value;
    }
    if (exponent == 2) {
        return root2(value);
    }
    U lo = 1;
    U hi = root2(value) + 1;
    while (lo + 1 < hi) {
        U middle = (lo + hi) / 2;
        if (power_le(middle, {exponent, value})) {
            lo = middle;
        } else {
            hi = middle;
        }
    }
    return lo;
}
struct Wheel {
    std::array<U, wheel_modulus> pref{}, back{};
    std::array<U, wheel_unit_count> units{};
    constexpr Wheel() noexcept {
        U count = 0;
        int last = -1;
        for (int residue = 0; residue < wheel_modulus; ++residue) {
            if (std::gcd(residue, wheel_modulus) == 1) {
                units[count++] = static_cast<U>(residue);
                last = residue;
            }
            pref[static_cast<std::size_t>(residue)] = count;
            back[static_cast<std::size_t>(residue)] =
                static_cast<U>(residue - last);
        }
    }
    U rank(U value) const {
        return ((value / wheel_modulus) * wheel_unit_count) +
               pref[value % wheel_modulus];
    }
    U unit(U index) const {
        return (((index - 1) / wheel_unit_count) * wheel_modulus) +
               units[(index - 1) % wheel_unit_count];
    }
    U canon(U value) const {
        U distance = back[value % wheel_modulus];
        return value < distance ? 0 : value - distance;
    }
    U base(U value) const {
        U count = rank(value);
        return (count != 0U) ? count - 1 : 0;
    }
    static U fixed(U value) {
        return static_cast<U>(value >= 2) + static_cast<U>(value >= 3) +
               static_cast<U>(value >= wheel_prime_five) +
               static_cast<U>(value >= wheel_prime_seven);
    }
};
constexpr Wheel wheel;
} // namespace

#endif
