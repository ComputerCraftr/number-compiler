#include "backward_radix.hpp"
#include <array>
#include <cstdint>
#include <ios>
#include <iostream>
#include <vector>

constexpr unsigned band_width = 24;
constexpr unsigned sentinel = 42;
constexpr unsigned sentinel_digit = 7;
constexpr unsigned decimal_base = 10;
constexpr unsigned nonunit_denominator = 6;
constexpr unsigned prime_denominator = 11;
constexpr unsigned short_band = 8;
constexpr unsigned oversized_band = 4097;
constexpr auto oversized_start = 1ULL << 63U;

namespace backward = number_compiler::native::backward_radix;

int main() try {
    for (const std::uint64_t denominator : std::array{11ULL, 2147483647ULL}) {
        const std::uint64_t numerator = denominator == 11U ? 3U : 123456789U;
        for (const unsigned radix : std::array{6U, 8U, 10U, 14U}) {
            for (const std::uint64_t start :
                 std::array{0ULL, 1ULL, 31ULL, (1ULL << 40U) + 17ULL}) {
                backward::Band band;
                if (!backward::issue(numerator, denominator, radix, start,
                                     band_width, band)) {
                    return 1;
                }
                std::cout << numerator << ' ' << denominator << ' ' << radix
                          << ' ' << start << ' ' << band.initial << ' '
                          << band.final << ' ' << band.inverse << ' '
                          << band.euclid_steps << ' ' << band.power_products
                          << ' ' << band.digit_steps << ' ' << std::hex;
                for (const auto digit : band.digits) {
                    std::cout << static_cast<unsigned>(digit);
                }
                std::cout << std::dec << '\n';
            }
        }
    }
    backward::Band rejected;
    rejected.initial = sentinel;
    rejected.digits = {sentinel_digit};
    if (backward::issue(1U, nonunit_denominator, decimal_base, 0U, short_band,
                        rejected) ||
        backward::issue(1U, 1U, decimal_base, 0U, short_band, rejected) ||
        backward::issue(0U, prime_denominator, decimal_base, 0U, short_band,
                        rejected) ||
        backward::issue(1U, prime_denominator, decimal_base, 0U, oversized_band,
                        rejected) ||
        backward::issue(1U, prime_denominator, decimal_base, oversized_start,
                        short_band, rejected) ||
        rejected.initial != sentinel ||
        rejected.digits != std::vector<std::uint8_t>{sentinel_digit}) {
        return 2;
    }
} catch (...) {
    return 3;
}
