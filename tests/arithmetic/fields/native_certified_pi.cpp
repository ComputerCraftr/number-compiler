#include "certified_pi.hpp"
#include <array>
#include <iomanip>
#include <iostream>
#include <limits>

namespace pi = number_compiler::native::certified_pi;

static void emit(unsigned offset, unsigned radix, unsigned digits) {
    pi::Word result{0x1234U, 0U, 0U};
    unsigned cost = 0;
    pi::Stats stats{};
    const bool accepted = pi::floor(offset, radix, digits, result, cost, stats);
    std::cout << offset << ' ' << radix << ' ' << digits << ' ' << accepted
              << ' ' << std::hex << std::setfill('0') << std::setw(16)
              << result[2] << std::setw(16) << result[1] << std::setw(16)
              << result[0] << std::dec << ' ' << cost << ' ' << stats.divisions
              << ' ' << stats.division_chunks << '\n';
}

int main() {
    constexpr unsigned limit = std::numeric_limits<unsigned>::max();
    for (const auto initial :
         std::array{pi::Stats{limit, 0U}, pi::Stats{0U, limit}}) {
        auto stats = initial;
        pi::Word result{};
        unsigned cost = 0;
        if (pi::floor(120U, 8U, 8U, result, cost, stats) ||
            stats.divisions != initial.divisions ||
            stats.division_chunks != initial.division_chunks ||
            result != pi::Word{}) {
            return 1;
        }
    }
    for (const unsigned offset : std::array{0U, 120U}) {
        for (const unsigned radix : std::array{6U, 8U, 10U, 14U}) {
            for (const unsigned digits : std::array{0U, 8U, 16U, 32U}) {
                emit(offset, radix, digits);
            }
        }
    }
    // Directed first-pass bounds straddle 201 at radix 2, six places.
    emit(0U, 2U, 6U);
    // These decline before exposing a partial result.
    emit(0U, 36U, 32U);
    emit(4096U, 8U, 0U);
    emit(0U, 8U, 33U);
}
