#include "certified_pi.hpp"
#include <array>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>

constexpr unsigned sentinel = 0x1234;
constexpr int hex_width = 16;
constexpr unsigned corrupted_width = 12;
constexpr unsigned capacity = 32;
constexpr unsigned first_width = 8;
constexpr unsigned extended_width = 16;
constexpr unsigned octal = 8;
constexpr unsigned overflow_offset = 120;
constexpr unsigned straddle_width = 6;
constexpr unsigned unsupported_radix = 36;
constexpr unsigned outside_offset = 4096;

namespace pi = number_compiler::native::certified_pi;

static void emit(unsigned offset, unsigned radix, unsigned digits) {
    pi::Word result{sentinel, 0U, 0U};
    unsigned cost = 0;
    pi::Stats stats{};
    const bool accepted = pi::floor(offset, radix, digits, result, cost, stats);
    std::cout << offset << ' ' << radix << ' ' << digits << ' ' << accepted
              << ' ' << std::hex << std::setfill('0') << std::setw(hex_width)
              << result[2] << std::setw(hex_width) << result[1]
              << std::setw(hex_width) << result[0] << std::dec << ' ' << cost
              << ' ' << stats.divisions << ' ' << stats.division_chunks << '\n';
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
    if (pi::refine(context, corrupted_width, context.committed) ||
        context.committed != corrupted ||
        pi::refine(context, corrupted_width, word) ||
        pi::refine(context, capacity + 1, word)) {
        return false;
    }
    pi::SourceContext alias{offset, radix};
    return pi::refine(alias, first_width, alias.committed) &&
           pi::refine(alias, extended_width, alias.committed) &&
           alias.precision == extended_width;
}

int main() {
    constexpr unsigned limit = std::numeric_limits<unsigned>::max();
    for (const auto initial :
         std::array{pi::Stats{limit, 0U}, pi::Stats{0U, limit}}) {
        auto stats = initial;
        pi::Word result{};
        unsigned cost = 0;
        if (pi::floor(overflow_offset, octal, first_width, result, cost,
                      stats) ||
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
    emit(0U, 2U, straddle_width);
    // These decline before exposing a partial result.
    emit(0U, unsupported_radix, capacity);
    emit(outside_offset, octal, 0U);
    emit(0U, octal, capacity + 1);
}
