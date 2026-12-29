#ifndef NUMBER_COMPILER_CERTIFIED_AFFINE_ROOT_HPP
#define NUMBER_COMPILER_CERTIFIED_AFFINE_ROOT_HPP

#include "certified_pi.hpp"
#include "certified_root.hpp"
#include "small_integer_root.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <initializer_list>
#include <span>

namespace number_compiler::native::certified_affine_root {
constexpr unsigned max_offset = 15U;
constexpr unsigned max_denominator = 15U;
constexpr unsigned max_source_digits = certified_root::max_source_digits;
constexpr unsigned source_slots = max_source_digits + 1U;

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
    std::array<bool, source_slots> present{};
    std::array<unsigned, source_slots> costs{};
    std::array<certified_pi::Word, source_slots> floors{};
    std::array<std::array<std::uint8_t, max_source_digits>, source_slots>
        digits{};
};

inline bool initialize(Context &context, unsigned long offset,
                       unsigned long radicand, unsigned long divisor,
                       unsigned radix) {
    if (offset > max_offset || radicand == 0U ||
        radicand > number_compiler::native::root_u8_max || divisor == 0U ||
        divisor > max_denominator || radix < 2U ||
        radix > certified_root::max_source_radix) {
        return false;
    }
    certified_root::Context root{static_cast<unsigned>(radicand), 1U, 0U};
    unsigned anchor = 0;
    if (!certified_root::small_sqrt(root, root.numerator, anchor) ||
        static_cast<unsigned long>(anchor) * anchor == radicand) {
        return false;
    }
    root.whole = anchor;
    root.radix = radix;
    context = Context{
        root,
        static_cast<unsigned>(offset),
        static_cast<unsigned>(divisor),
        static_cast<unsigned>(
            std::bit_width(std::max({offset, radicand, divisor, 1UL}))),
        static_cast<unsigned>((offset + anchor) / divisor),
    };
    return true;
}

inline bool refine_exact(void *opaque, unsigned target,
                         std::array<std::uint8_t, max_source_digits> &digits) {
    auto &context = *static_cast<Context *>(opaque);
    if (context.root.radix < 2U ||
        context.root.radix > certified_root::max_source_radix ||
        context.denominator == 0U || target > max_source_digits) {
        return false;
    }
    if (context.present[target]) {
        context.source_cost = context.costs[target];
        digits = context.digits[target];
        return true;
    }
    if (target != 0U) {
        std::array<std::uint8_t, max_source_digits> unused{};
        if (!certified_root::refine_exact(&context.root, target, unused) ||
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
    const auto issued_floor = scale;
    certified_pi::extract_digits(
        scale, context.root.radix,
        std::span<std::uint8_t>(proposal.data(), target), context.stats);
    if (scale != certified_pi::Word{context.whole, 0U, 0U}) {
        return false;
    }
    for (unsigned previous = 1U; previous <= max_source_digits; ++previous) {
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
    context.floors[target] = issued_floor;
    context.digits[target] = proposal;
    digits = proposal;
    ++context.refinements;
    return true;
}
inline bool refine(void *opaque, unsigned target,
                   std::array<std::uint8_t, max_source_digits> &digits) {
    if (target != 0U && target != certified_root::first_refinement_digits &&
        target != certified_root::middle_refinement_digits &&
        target != max_source_digits) {
        return false;
    }
    return refine_exact(opaque, target, digits);
}
inline unsigned cost(void *opaque) {
    return static_cast<Context *>(opaque)->source_cost;
}
} // namespace number_compiler::native::certified_affine_root
#endif
