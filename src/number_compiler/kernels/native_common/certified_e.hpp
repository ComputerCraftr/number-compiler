#ifndef NUMBER_COMPILER_CERTIFIED_E_HPP
#define NUMBER_COMPILER_CERTIFIED_E_HPP

#include "certified_pi.hpp"
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <span>

namespace number_compiler::native::certified_e {
// Exact factorial enclosures, bounded by the same three-limb arithmetic as pi.
struct Context {
    unsigned offset;
    unsigned radix{8U};
    unsigned source_cost{};
    unsigned refinements{};
    unsigned factorial_steps{};
    unsigned limb_operations{};
    certified_pi::Stats stats{};
    std::array<bool, 33> present{};
    std::array<unsigned, 33> costs{};
    std::array<certified_pi::Word, 33> floors{};
    std::array<std::array<std::uint8_t, 32>, 33> digits{};
};

inline bool less(const certified_pi::Word &left,
                 const certified_pi::Word &right) {
    for (std::size_t index = left.size(); index > 0U; --index) {
        if (left[index - 1U] != right[index - 1U]) {
            return left[index - 1U] < right[index - 1U];
        }
    }
    return false;
}

// For rem < denominator, add rem exactly radix times while reducing after
// each addition. Comparing to denominator-rem prevents an overflowing sum.
inline bool scale_remainder(certified_pi::Word &remainder,
                            const certified_pi::Word &denominator,
                            unsigned radix, unsigned &digit,
                            unsigned &operations) {
    auto gap = denominator;
    ++operations;
    if (!certified_pi::subtract_word(gap, remainder)) {
        return false;
    }
    certified_pi::Word accumulated{};
    digit = 0U;
    for (unsigned index = 0U; index < radix; ++index) {
        ++operations;
        if (less(accumulated, gap)) {
            ++operations;
            if (!certified_pi::add_word(accumulated, remainder)) {
                return false;
            }
        } else {
            ++operations;
            if (!certified_pi::subtract_word(accumulated, gap)) {
                return false;
            }
            ++digit;
        }
    }
    remainder = accumulated;
    return digit < radix;
}

inline bool scaled_factorial_quotient(const certified_pi::Word &partial,
                                      const certified_pi::Word &factorial,
                                      unsigned radix, unsigned places,
                                      certified_pi::Word &quotient,
                                      certified_pi::Word &remainder,
                                      unsigned &operations) {
    remainder = partial;
    operations += 2U;
    if (!certified_pi::subtract_word(remainder, factorial) ||
        !certified_pi::subtract_word(remainder, factorial)) {
        return false;
    }
    ++operations;
    if (!less(remainder, factorial)) {
        return false;
    }
    quotient = certified_pi::Word{2U, 0U, 0U};
    for (unsigned index = 0U; index < places; ++index) {
        unsigned digit = 0U;
        if (!scale_remainder(remainder, factorial, radix, digit, operations)) {
            return false;
        }
        const certified_pi::Word addend{digit, 0U, 0U};
        operations += 2U;
        if (!certified_pi::multiply_small(quotient, radix) ||
            !certified_pi::add_word(quotient, addend)) {
            return false;
        }
    }
    return true;
}

inline bool refine_exact(void *opaque, unsigned target,
                         std::array<std::uint8_t, 32> &digits) {
    auto &context = *static_cast<Context *>(opaque);
    if (context.offset > 4095U || context.radix < 2U || context.radix > 16U ||
        target > 32U) {
        return false;
    }
    if (context.present[target]) {
        context.source_cost = context.costs[target];
        digits = context.digits[target];
        return true;
    }
    certified_pi::Word scale{1U, 0U, 0U};
    unsigned operations = 0;
    for (unsigned index = 0; index < target; ++index) {
        if (!certified_pi::multiply_small(scale, context.radix)) {
            return false;
        }
        ++operations;
    }
    const unsigned offset_bits =
        static_cast<unsigned>(std::bit_width(context.offset));
    const unsigned scale_bits = certified_pi::bit_length(scale);
    unsigned cost =
        (static_cast<unsigned>(std::bit_width(context.radix - 1U)) * target) +
        (offset_bits == 0U ? 1U : offset_bits) + 1U + offset_bits + scale_bits +
        1U;
    certified_pi::Word anchor = scale;
    if (!certified_pi::multiply_small(anchor, context.offset)) {
        return false;
    }
    ++operations;
    certified_pi::Word factorial{1U, 0U, 0U}, partial{2U, 0U, 0U};
    certified_pi::Word floor{};
    certified_pi::Stats stats{};
    unsigned order = 1U;
    for (; order <= 64U; ++order) {
        cost += scale_bits + certified_pi::bit_length(partial) +
                certified_pi::bit_length(factorial) +
                static_cast<unsigned>(std::bit_width(order));
        certified_pi::Word numerator = partial;
        bool numerator_fits = true;
        for (unsigned index = 0; index < target; ++index) {
            ++operations;
            if (!certified_pi::multiply_small(numerator, context.radix)) {
                numerator_fits = false;
                break;
            }
        }
        certified_pi::Word quotient{}, remainder{};
        if (numerator_fits) {
            quotient = numerator;
            for (unsigned divisor = 2U; divisor <= order; ++divisor) {
                certified_pi::divide_small(quotient, divisor, stats);
            }
            auto product = quotient;
            for (unsigned divisor = 2U; divisor <= order; ++divisor) {
                ++operations;
                if (!certified_pi::multiply_small(product, divisor)) {
                    return false;
                }
            }
            remainder = numerator;
            ++operations;
            if (!certified_pi::subtract_word(remainder, product)) {
                return false;
            }
        } else if (!scaled_factorial_quotient(partial, factorial, context.radix,
                                              target, quotient, remainder,
                                              operations)) {
            return false;
        }
        // order*remainder + scale < order*factorial iff
        // scale < order*(factorial-remainder). An overflowing product is
        // strictly larger than the already bounded scale.
        auto gap = factorial;
        ++operations;
        if (!certified_pi::subtract_word(gap, remainder)) {
            return false;
        }
        ++operations;
        const bool gap_fits = certified_pi::multiply_small(gap, order);
        bool enclosed = !gap_fits;
        if (gap_fits) {
            ++operations;
            enclosed = less(scale, gap);
        }
        if (enclosed) {
            floor = anchor;
            ++operations;
            if (!certified_pi::add_word(floor, quotient)) {
                return false;
            }
            break;
        }
        operations += 3U;
        if (order == 64U ||
            !certified_pi::multiply_small(factorial, order + 1U) ||
            !certified_pi::multiply_small(partial, order + 1U) ||
            !certified_pi::increment(partial)) {
            return false;
        }
    }
    std::array<std::uint8_t, 32> proposal{};
    const auto issued_floor = floor;
    certified_pi::extract_digits(
        floor, context.radix, std::span<std::uint8_t>(proposal.data(), target),
        stats);
    if (floor != certified_pi::Word{context.offset + 2U, 0U, 0U}) {
        return false;
    }
    for (unsigned previous = 1U; previous <= 32U; ++previous) {
        if (context.present[previous]) {
            const unsigned shared = previous < target ? previous : target;
            for (unsigned index = 0; index < shared; ++index) {
                if (proposal[index] != context.digits[previous][index]) {
                    return false;
                }
            }
        }
    }
    constexpr auto limit = std::numeric_limits<unsigned>::max();
    if (context.stats.divisions > limit - stats.divisions ||
        context.stats.division_chunks > limit - stats.division_chunks ||
        context.factorial_steps > limit - order ||
        context.limb_operations > limit - operations) {
        return false;
    }
    context.stats.divisions += stats.divisions;
    context.stats.division_chunks += stats.division_chunks;
    context.factorial_steps += order;
    context.limb_operations += operations;
    context.source_cost = cost;
    context.costs[target] = cost;
    context.present[target] = true;
    context.floors[target] = issued_floor;
    context.digits[target] = proposal;
    ++context.refinements;
    digits = proposal;
    return true;
}
inline bool refine(void *opaque, unsigned target,
                   std::array<std::uint8_t, 32> &digits) {
    if (target != 0U && target != 8U && target != 16U && target != 32U) {
        return false;
    }
    return refine_exact(opaque, target, digits);
}
inline unsigned cost(void *opaque) {
    return static_cast<Context *>(opaque)->source_cost;
}
} // namespace number_compiler::native::certified_e
#endif
