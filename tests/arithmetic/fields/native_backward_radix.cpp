#include "backward_radix.hpp"
#include <array>
#include <cstdint>
#include <ios>
#include <iostream>
#include <vector>

namespace backward = number_compiler::native::backward_radix;

int main() try {
    for (const std::uint64_t denominator : std::array{11ULL, 2147483647ULL}) {
        const std::uint64_t numerator = denominator == 11U ? 3U : 123456789U;
        for (const unsigned radix : std::array{6U, 8U, 10U, 14U}) {
            for (const std::uint64_t start :
                 std::array{0ULL, 1ULL, 31ULL, (1ULL << 40U) + 17ULL}) {
                backward::Band band;
                if (!backward::issue(numerator, denominator, radix, start, 24U,
                                     band)) {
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
    rejected.initial = 42U;
    rejected.digits = {7U};
    if (backward::issue(1U, 6U, 10U, 0U, 8U, rejected) ||
        backward::issue(1U, 1U, 10U, 0U, 8U, rejected) ||
        backward::issue(0U, 11U, 10U, 0U, 8U, rejected) ||
        backward::issue(1U, 11U, 10U, 0U, 4097U, rejected) ||
        backward::issue(1U, 11U, 10U, 1ULL << 63U, 8U, rejected) ||
        rejected.initial != 42U ||
        rejected.digits != std::vector<std::uint8_t>{7U}) {
        return 2;
    }
} catch (...) {
    return 3;
}
