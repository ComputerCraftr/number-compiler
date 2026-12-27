#include "certified_affine_root.hpp"
#include "certified_root.hpp"
#include <array>
#include <cstdint>
#include <iostream>

namespace affine = number_compiler::native::certified_affine_root;
namespace root = number_compiler::native::certified_root;

int main() {
    for (const unsigned radix : std::array{6U, 8U, 10U}) {
        root::Context seed{5U, 1U, 2U};
        seed.radix = radix;
        affine::Context context{seed, 1U, 2U, 3U, 1U};
        std::array<std::uint8_t, 32> digits{};
        for (const unsigned width : std::array{0U, 8U, 16U, 32U}) {
            if (!affine::refine(&context, width, digits)) {
                return 1;
            }
            std::cout << radix << ' ' << width << ' ' << context.source_cost
                      << " 1";
            for (unsigned index = 0; index < width; ++index) {
                std::cout << static_cast<unsigned>(digits[index]);
            }
            std::cout << '\n';
        }
        const auto before = context.stats.divisions;
        if (!affine::refine(&context, 8U, digits) ||
            context.stats.divisions != before || context.refinements != 4U ||
            affine::refine(&context, 7U, digits)) {
            return 2;
        }
    }
    for (const unsigned radix : std::array{6U, 8U, 10U, 14U}) {
        for (const unsigned width : std::array{1U, 7U, 9U, 15U}) {
            root::Context seed{5U, 1U, 2U};
            seed.radix = radix;
            affine::Context exact{seed, 1U, 2U, 3U, 1U};
            std::array<std::uint8_t, 32> digits{};
            if (!affine::refine_exact(&exact, width, digits)) {
                return 3;
            }
            std::cout << radix << ' ' << width << ' ' << exact.source_cost
                      << " 1" << std::hex;
            for (unsigned index = 0; index < width; ++index) {
                std::cout << static_cast<unsigned>(digits[index]);
            }
            std::cout << std::dec << '\n';
        }
    }
}
