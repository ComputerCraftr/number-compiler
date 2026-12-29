#ifndef NUMBER_COMPILER_BACKWARD_RADIX_HPP
#define NUMBER_COMPILER_BACKWARD_RADIX_HPP

#include <cstdint>
#include <numeric>
#include <utility>
#include <vector>

namespace number_compiler::native::backward_radix {
constexpr unsigned max_denominator = 2147483647U;
constexpr unsigned max_radix = 36U;
constexpr unsigned max_digits = 4096U;
constexpr std::uint64_t max_start = 9223372036854775807ULL;
struct Band {
    std::vector<std::uint8_t> digits;
    std::uint64_t initial{};
    std::uint64_t final{};
    std::uint64_t inverse{};
    unsigned euclid_steps{};
    unsigned power_products{};
    unsigned digit_steps{};
};

// Products of residues fit in 62 bits because the denominator is < 2^31.
inline bool issue(std::uint64_t numerator, std::uint64_t denominator,
                  unsigned radix, std::uint64_t start, unsigned count,
                  Band &result) {
    if (denominator < 2U || denominator > max_denominator || numerator == 0U ||
        numerator >= denominator || radix < 2U || radix > max_radix ||
        count > max_digits || start > max_start ||
        std::gcd(numerator, denominator) != 1U ||
        std::gcd(static_cast<std::uint64_t>(radix), denominator) != 1U) {
        return false;
    }
    std::int64_t previous = 0;
    std::int64_t current = 1;
    auto remainder = static_cast<std::int64_t>(denominator);
    auto next_remainder = static_cast<std::int64_t>(radix);
    unsigned euclid_steps = 0;
    while (next_remainder != 0) {
        const auto quotient = remainder / next_remainder;
        const auto rest = remainder - (quotient * next_remainder);
        const auto coefficient = previous - (quotient * current);
        previous = current;
        current = coefficient;
        remainder = next_remainder;
        next_remainder = rest;
        ++euclid_steps;
    }
    if (remainder != 1) {
        return false;
    }
    const auto modulus = static_cast<std::int64_t>(denominator);
    const auto inverse =
        static_cast<std::uint64_t>(((previous % modulus) + modulus) % modulus);
    auto exponent = start;
    auto base = inverse;
    std::uint64_t power = 1U;
    unsigned products = 0;
    while (exponent != 0U) {
        if ((exponent & 1U) != 0U) {
            power = (power * base) % denominator;
            ++products;
        }
        exponent >>= 1U;
        if (exponent != 0U) {
            base = (base * base) % denominator;
            ++products;
        }
    }
    auto state = (numerator * power) % denominator;
    Band proposal;
    proposal.initial = state;
    proposal.inverse = inverse;
    proposal.euclid_steps = euclid_steps;
    proposal.power_products = products;
    proposal.digits.reserve(count);
    for (unsigned index = 0; index < count; ++index) {
        const auto prior = (inverse * state) % denominator;
        const auto scaled = static_cast<std::uint64_t>(radix) * prior;
        if (scaled < state) {
            return false;
        }
        const auto difference = scaled - state;
        if (difference % denominator != 0U) {
            return false;
        }
        const auto digit = difference / denominator;
        if (digit >= radix) {
            return false;
        }
        proposal.digits.push_back(static_cast<std::uint8_t>(digit));
        state = prior;
        ++proposal.digit_steps;
    }
    proposal.final = state;
    result = std::move(proposal);
    return true;
}
} // namespace number_compiler::native::backward_radix
#endif
