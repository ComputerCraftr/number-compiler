#ifndef NUMBER_COMPILER_CERTIFIED_AFFINE_ROOT_HPP
#define NUMBER_COMPILER_CERTIFIED_AFFINE_ROOT_HPP

#include "certified_pi.hpp"
#include "certified_root.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <initializer_list>
#include <span>

namespace number_compiler::native::certified_affine_root {
// Bounded (a + sqrt(c))/d, with b=1. Each requested prefix is retained
// exactly; a later shorter request never truncates the committed source.
struct Context {
    certified_root::Context root;
    unsigned offset;
    unsigned denominator;
    unsigned bits;
    unsigned whole;
    unsigned source_cost{};
    unsigned refinements{};
    certified_pi::Stats stats{};
    std::array<bool, 33> present{};
    std::array<unsigned, 33> costs{};
    std::array<std::array<std::uint8_t, 32>, 33> digits{};
};

inline bool refine(void *opaque, unsigned target,
                   std::array<std::uint8_t, 32> &digits) {
    auto &context = *static_cast<Context *>(opaque);
    if (context.root.radix < 2U || context.root.radix > 16U ||
        context.denominator == 0U ||
        (target != 0U && target != 8U && target != 16U && target != 32U)) {
        return false;
    }
    if (context.present[target]) {
        context.source_cost = context.costs[target];
        digits = context.digits[target];
        return true;
    }
    if (target != 0U) {
        std::array<std::uint8_t, 32> unused{};
        if (!certified_root::refine(&context.root, target, unused) ||
            context.root.precision != target) {
            return false;
        }
    }
    certified_pi::Word scale{1U, 0U, 0U};
    for (unsigned index = 0; index < target; ++index) {
        if (!certified_pi::multiply_small(scale, context.root.radix)) {
            return false;
        }
    }
    context.source_cost =
        (static_cast<unsigned>(std::bit_width(context.root.radix - 1U)) *
         target) +
        (2U * context.bits) + (4U * certified_pi::bit_length(scale)) + 2U;
    if (!certified_pi::multiply_small(scale, context.offset)) {
        return false;
    }
    const certified_pi::Word root{
        target == 0U ? context.root.whole : context.root.prefix[0],
        target == 0U ? 0U : context.root.prefix[1],
        0U,
    };
    if (!certified_pi::add_word(scale, root)) {
        return false;
    }
    certified_pi::divide_small(scale, context.denominator, context.stats);
    auto proposal = digits;
    certified_pi::extract_digits(
        scale, context.root.radix,
        std::span<std::uint8_t>(proposal.data(), target), context.stats);
    if (scale != certified_pi::Word{context.whole, 0U, 0U}) {
        return false;
    }
    for (unsigned previous : {8U, 16U, 32U}) {
        if (!context.present[previous]) {
            continue;
        }
        const unsigned shared = std::min(previous, target);
        if (!std::equal(proposal.begin(), proposal.begin() + shared,
                        context.digits[previous].begin())) {
            return false;
        }
    }
    context.present[target] = true;
    context.costs[target] = context.source_cost;
    context.digits[target] = proposal;
    digits = proposal;
    ++context.refinements;
    return true;
}
inline unsigned cost(void *opaque) {
    return static_cast<Context *>(opaque)->source_cost;
}
} // namespace number_compiler::native::certified_affine_root
#endif
