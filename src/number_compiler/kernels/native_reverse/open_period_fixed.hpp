#ifndef NUMBER_COMPILER_OPEN_PERIOD_FIXED_HPP
#define NUMBER_COMPILER_OPEN_PERIOD_FIXED_HPP

#include "packed_even_h.hpp"
#include <cstdint>
#include <numeric>

namespace open_period_fixed {
constexpr unsigned max_denominator = 1000000;
constexpr unsigned max_period = 12;
struct Result {
    bool closed = false;
    unsigned source_digits = 0;
};

// The caller restricts q to one million and the period to twelve digits.
// Only source remainders and two local carries are retained; no orbit tape.
inline Result check(std::uint64_t numerator, std::uint64_t denominator,
                    unsigned radix, unsigned multiplier) {
    Result result{};
    if (numerator == 0 || numerator >= denominator ||
        denominator > max_denominator || multiplier < 2 ||
        radix % multiplier != 0 ||
        std::gcd(denominator, static_cast<std::uint64_t>(radix)) != 1) {
        return result;
    }
    const auto quotient = radix / multiplier;
    auto remainder = numerator;
    unsigned previous = 0;
    for (unsigned index = 0; index < max_period; ++index) {
        remainder *= radix;
        const auto digit = static_cast<unsigned>(remainder / denominator);
        remainder %= denominator;
        ++result.source_digits;
        // Pair's low c2 and high r2 are the quotient and remainder of
        // multiplier * (digit % quotient) + previous / quotient.
        const auto action = reflected_multiply::packed_even_h::pair({
            static_cast<int>(previous * radix),
            static_cast<int>(digit),
            static_cast<int>(radix),
            static_cast<int>(multiplier),
        });
        if (digit / multiplier != static_cast<unsigned>(action.high.r2) ||
            previous % multiplier != static_cast<unsigned>(action.low.c2)) {
            return result;
        }
        previous = digit;
        if (remainder == numerator) {
            result.closed =
                previous / quotient == 0 && previous % multiplier == 0;
            return result;
        }
    }
    return result;
}
} // namespace open_period_fixed
#endif
