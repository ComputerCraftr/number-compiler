#include "certified_pi.hpp"
#include <array>
#include <cstdint>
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

static bool check_source(unsigned offset, unsigned radix) {
    pi::SourceContext context{offset, radix};
    std::array<std::uint8_t, pi::max_source_digits> word{};
    for (const auto width : std::array{0U, 8U, 32U, 16U, 8U}) {
        const auto issued = context.refinements;
        const auto divisions = context.stats.divisions;
        const bool cached = context.present[width];
        pi::Word floor{};
        pi::Stats stats{};
        unsigned cost = 0;
        if (!pi::floor(offset, radix, width, floor, cost, stats) ||
            !pi::refine(context, width, word) || context.source_cost != cost ||
            context.refinements != issued + (cached ? 0U : 1U) ||
            (cached && context.stats.divisions != divisions)) {
            return false;
        }
        for (unsigned position = width; position > 0U; --position) {
            if (pi::divide_small(floor, radix, stats) != word[position - 1U]) {
                return false;
            }
        }
        if (floor != pi::Word{offset + 3U, 0U, 0U}) {
            return false;
        }
    }
    context.committed[0] ^= 1U;
    const auto corrupted = context.committed;
    if (pi::refine(context, 12U, context.committed) ||
        context.committed != corrupted || pi::refine(context, 12U, word) ||
        pi::refine(context, 33U, word)) {
        return false;
    }
    pi::SourceContext alias{offset, radix};
    return pi::refine(alias, 8U, alias.committed) &&
           pi::refine(alias, 16U, alias.committed) && alias.precision == 16U;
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
            if (!check_source(offset, radix)) {
                return 2;
            }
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
