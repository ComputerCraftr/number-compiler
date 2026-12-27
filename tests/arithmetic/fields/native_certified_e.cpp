#include "certified_e.hpp"
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>

namespace source = number_compiler::native::certified_e;

int main() {
    for (const unsigned offset : std::array{0U, 120U, 4095U}) {
        for (const unsigned radix : std::array{6U, 8U, 10U, 14U}) {
            source::Context context{offset, radix};
            std::array<std::uint8_t, 32> digits{};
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
                if (!accepted &&
                    (context.refinements != prior.refinements ||
                     context.stats.divisions != prior.stats.divisions ||
                     digits != prior_digits)) {
                    return 1;
                }
            }
            const auto divisions = context.stats.divisions;
            const auto refinements = context.refinements;
            if (!source::refine(&context, 8U, digits) ||
                context.stats.divisions != divisions ||
                context.refinements != refinements ||
                source::refine(&context, 7U, digits)) {
                return 2;
            }
        }
    }
    for (const unsigned radix : std::array{6U, 8U, 10U, 14U}) {
        for (const unsigned width : std::array{1U, 7U, 9U, 15U, 29U, 32U}) {
            source::Context exact{120U, radix};
            std::array<std::uint8_t, 32> fraction{};
            if (!source::refine_exact(&exact, width, fraction)) {
                return 4;
            }
            std::cout << 120U << ' ' << radix << ' ' << width << " 1 "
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
    source::Context overflow{0U, 8U};
    overflow.stats.divisions = std::numeric_limits<unsigned>::max();
    std::array<std::uint8_t, 32> digits{};
    if (source::refine(&overflow, 8U, digits) || overflow.present[8] ||
        overflow.refinements != 0U ||
        overflow.stats.divisions != std::numeric_limits<unsigned>::max()) {
        return 3;
    }
    source::Context operations_overflow{0U, 14U};
    operations_overflow.limb_operations = std::numeric_limits<unsigned>::max();
    const auto prior = digits;
    if (source::refine_exact(&operations_overflow, 29U, digits) ||
        operations_overflow.present[29] ||
        operations_overflow.refinements != 0U ||
        operations_overflow.limb_operations !=
            std::numeric_limits<unsigned>::max() ||
        digits != prior) {
        return 5;
    }
}
