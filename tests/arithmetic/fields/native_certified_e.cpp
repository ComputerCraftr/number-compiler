#include "certified_e.hpp"
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>

constexpr unsigned capacity = 32;
constexpr unsigned cached_width = 8;
constexpr unsigned exact_offset = 120;
constexpr unsigned octal = 8;
constexpr unsigned wide_radix = 14;
constexpr unsigned exact_width = 29;
constexpr int operations_failure = 5;

namespace source = number_compiler::native::certified_e;

static void emit_fraction(bool accepted, unsigned width,
                          const std::array<std::uint8_t, capacity> &digits) {
    if (width == 0U || !accepted) {
        std::cout << '-';
    } else {
        std::cout << std::hex;
        for (unsigned index = 0; index < width; ++index) {
            std::cout << static_cast<unsigned>(digits[index]);
        }
        std::cout << std::dec;
    }
    std::cout << '\n';
}

static int check_refinement() {
    for (const unsigned offset : std::array{0U, 120U, 4095U}) {
        for (const unsigned radix : std::array{6U, 8U, 10U, 14U}) {
            source::Context context{offset, radix};
            std::array<std::uint8_t, capacity> digits{};
            for (const unsigned width : std::array{0U, 8U, 16U, 32U}) {
                const auto prior = context;
                const auto prior_digits = digits;
                const bool accepted = source::refine(&context, width, digits);
                std::cout << offset << ' ' << radix << ' ' << width << ' '
                          << accepted << ' ' << context.source_cost << ' '
                          << context.limb_operations - prior.limb_operations
                          << ' '
                          << context.stats.divisions - prior.stats.divisions
                          << ' '
                          << context.stats.division_chunks -
                                 prior.stats.division_chunks
                          << ' '
                          << context.factorial_steps - prior.factorial_steps
                          << ' ';
                emit_fraction(accepted, width, digits);
                if (!accepted &&
                    (context.refinements != prior.refinements ||
                     context.stats.divisions != prior.stats.divisions ||
                     digits != prior_digits)) {
                    return 1;
                }
            }
            const auto divisions = context.stats.divisions;
            const auto refinements = context.refinements;
            if (!source::refine(&context, cached_width, digits) ||
                context.stats.divisions != divisions ||
                context.refinements != refinements ||
                source::refine(&context, cached_width - 1, digits)) {
                return 2;
            }
        }
    }
    return 0;
}
int main() {
    const auto status = check_refinement();
    if (status != 0) {
        return status;
    }
    for (const unsigned radix : std::array{6U, 8U, 10U, 14U}) {
        for (const unsigned width : std::array{1U, 7U, 9U, 15U, 29U, 32U}) {
            source::Context exact{exact_offset, radix};
            std::array<std::uint8_t, capacity> fraction{};
            if (!source::refine_exact(&exact, width, fraction)) {
                return 4;
            }
            std::cout << exact_offset << ' ' << radix << ' ' << width << " 1 "
                      << exact.source_cost << ' ' << exact.limb_operations
                      << ' ' << exact.stats.divisions << ' '
                      << exact.stats.division_chunks << ' '
                      << exact.factorial_steps << ' ' << std::hex;
            for (unsigned index = 0; index < width; ++index) {
                std::cout << static_cast<unsigned>(fraction[index]);
            }
            std::cout << std::dec << '\n';
        }
    }
    source::Context overflow{0U, octal};
    overflow.stats.divisions = std::numeric_limits<unsigned>::max();
    std::array<std::uint8_t, capacity> digits{};
    if (source::refine(&overflow, cached_width, digits) ||
        overflow.present[cached_width] || overflow.refinements != 0U ||
        overflow.stats.divisions != std::numeric_limits<unsigned>::max()) {
        return 3;
    }
    source::Context operations_overflow{0U, wide_radix};
    operations_overflow.limb_operations = std::numeric_limits<unsigned>::max();
    const auto prior = digits;
    if (source::refine_exact(&operations_overflow, exact_width, digits) ||
        operations_overflow.present[exact_width] ||
        operations_overflow.refinements != 0U ||
        operations_overflow.limb_operations !=
            std::numeric_limits<unsigned>::max() ||
        digits != prior) {
        return operations_failure;
    }
}
