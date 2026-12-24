#pragma once

#include <cstdint>
#include <numeric>

namespace open_period_fixed {
struct Result {
    bool closed = false;
    unsigned source_digits = 0;
};

// The caller restricts q to one million and the period to twelve digits.
// Only source remainders and two local carries are retained; no orbit tape.
inline Result check(std::uint64_t numerator, std::uint64_t denominator,
                    unsigned radix, unsigned multiplier) {
    Result result{};
    if (numerator == 0 || numerator >= denominator || denominator > 1000000 ||
        multiplier < 2 || radix % multiplier != 0 ||
        std::gcd(denominator, static_cast<std::uint64_t>(radix)) != 1) {
        return result;
    }
    const auto quotient = radix / multiplier;
    auto remainder = numerator;
    unsigned upper = 0;
    unsigned lower = 0;
    for (unsigned index = 0; index < 12; ++index) {
        remainder *= radix;
        const auto digit = static_cast<unsigned>(remainder / denominator);
        remainder %= denominator;
        ++result.source_digits;
        const auto middle = multiplier * (digit % quotient) + upper;
        if (digit / multiplier != middle % quotient ||
            lower != middle / quotient) {
            return result;
        }
        upper = digit / quotient;
        lower = digit % multiplier;
        if (remainder == numerator) {
            result.closed = upper == 0 && lower == 0;
            return result;
        }
    }
    return result;
}
} // namespace open_period_fixed
