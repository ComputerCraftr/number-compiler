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
    unsigned small_multiplications{};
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
    unsigned multiplications = 0;
    for (unsigned index = 0; index < target; ++index) {
        if (!certified_pi::multiply_small(scale, context.radix)) {
            return false;
        }
        ++multiplications;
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
    ++multiplications;
    certified_pi::Word factorial{1U, 0U, 0U}, partial{2U, 0U, 0U};
    certified_pi::Word floor{};
    certified_pi::Stats stats{};
    unsigned order = 1U;
    for (; order <= 64U; ++order) {
        cost += scale_bits + certified_pi::bit_length(partial) +
                certified_pi::bit_length(factorial) +
                static_cast<unsigned>(std::bit_width(order));
        certified_pi::Word numerator = partial;
        for (unsigned index = 0; index < target; ++index) {
            if (!certified_pi::multiply_small(numerator, context.radix)) {
                return false;
            }
            ++multiplications;
        }
        auto quotient = numerator;
        for (unsigned divisor = 2U; divisor <= order; ++divisor) {
            certified_pi::divide_small(quotient, divisor, stats);
        }
        auto product = quotient;
        for (unsigned divisor = 2U; divisor <= order; ++divisor) {
            if (!certified_pi::multiply_small(product, divisor)) {
                return false;
            }
            ++multiplications;
        }
        auto remainder = numerator;
        if (!certified_pi::subtract_word(remainder, product)) {
            return false;
        }
        auto tail = remainder;
        auto denominator = factorial;
        if (!certified_pi::multiply_small(tail, order) ||
            !certified_pi::add_word(tail, scale) ||
            !certified_pi::multiply_small(denominator, order)) {
            return false;
        }
        multiplications += 2U;
        if (less(tail, denominator)) {
            floor = anchor;
            if (!certified_pi::add_word(floor, quotient)) {
                return false;
            }
            break;
        }
        if (order == 64U ||
            !certified_pi::multiply_small(factorial, order + 1U) ||
            !certified_pi::multiply_small(partial, order + 1U) ||
            !certified_pi::increment(partial)) {
            return false;
        }
        multiplications += 2U;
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
        context.small_multiplications > limit - multiplications) {
        return false;
    }
    context.stats.divisions += stats.divisions;
    context.stats.division_chunks += stats.division_chunks;
    context.factorial_steps += order;
    context.small_multiplications += multiplications;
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
