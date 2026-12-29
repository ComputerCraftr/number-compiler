#ifndef NUMBER_COMPILER_CERTIFIED_ROOT_HPP
#define NUMBER_COMPILER_CERTIFIED_ROOT_HPP

#include "small_integer_root.hpp"
#include "unsigned_limbs.hpp"

#include <array>
#include <cstddef>
#include <cstdint>

namespace number_compiler::native::certified_root {
inline constexpr unsigned max_source_digits = 32U;
inline constexpr unsigned max_source_radix = 16U;
inline constexpr unsigned first_refinement_digits = 8U;
inline constexpr unsigned middle_refinement_digits = 16U;
constexpr unsigned default_radix = 8U;

struct Context {
    unsigned numerator;
    unsigned denominator;
    unsigned whole;
    unsigned calls{};
    unsigned anchor_trials{};
    unsigned shifts{};
    unsigned divisions{};
    unsigned native_divisions{};
    unsigned digit_steps{};
    unsigned trial_steps{};
    unsigned limb_ops{};
    unsigned precision{};
    number_compiler::native::Limbs<2> prefix{};
    number_compiler::native::Limbs<2> remainder{};
    std::array<std::uint8_t, max_source_digits> committed{};
    unsigned radix{default_radix};
};

inline bool small_sqrt(Context &context, unsigned value, unsigned &out) {
    if (value > number_compiler::native::root_u8_max) {
        return false;
    }
    out = number_compiler::native::root_u8(value, context.anchor_trials);
    return true;
}

using Word = number_compiler::native::Limbs<2>;

inline bool multiply_word(const Word &input, std::uint64_t gain, Word &out,
                          unsigned &operations) {
    std::uint64_t carry = 0;
    for (std::size_t index = 0; index < out.size(); ++index) {
        out[index] =
            number_compiler::native::multiply_add(input[index], gain, carry);
        ++operations;
    }
    return carry == 0;
}

inline bool add_small(Word &word, std::uint64_t value, unsigned &operations) {
    std::uint64_t carry = 0;
    word[0] = number_compiler::native::add(word[0], value, carry);
    word[1] = number_compiler::native::add(word[1], 0U, carry);
    operations += 2U;
    return carry == 0;
}

inline bool no_greater(const Word &left, const Word &right) {
    return left[1] < right[1] || (left[1] == right[1] && left[0] <= right[0]);
}

inline bool subtract_word(const Word &left, const Word &right, Word &out,
                          unsigned &operations) {
    std::uint64_t borrow = 0;
    for (std::size_t index = 0; index < out.size(); ++index) {
        out[index] = number_compiler::native::subtract(
            {left[index], right[index]}, borrow);
        ++operations;
    }
    return borrow == 0;
}

// At precision k: p * radix^(2k) = q * prefix^2 + remainder.
// For radix 8, p,q <= 255 and k <= 32, prefix < 2^100 and remainder < 2^109;
// every scaled remainder and trial cost therefore fits in two limbs.
// limb_ops counts arithmetic primitives; trial_steps separately counts
// each bounded two-limb comparison.
inline bool root_digit(Context &context) {
    Word scaled{};
    if (context.radix < 2U || context.radix > max_source_radix ||
        !multiply_word(context.remainder,
                       static_cast<std::uint64_t>(context.radix) *
                           context.radix,
                       scaled, context.limb_ops)) {
        return false;
    }
    for (unsigned trial = context.radix; trial > 0U; --trial) {
        const auto digit = trial - 1U;
        ++context.trial_steps;
        Word polynomial{};
        Word cost{};
        if (!multiply_word(context.prefix, 2ULL * context.radix * digit,
                           polynomial, context.limb_ops) ||
            !add_small(polynomial, std::uint64_t{digit} * digit,
                       context.limb_ops) ||
            !multiply_word(polynomial, context.denominator, cost,
                           context.limb_ops)) {
            return false;
        }
        if (!no_greater(cost, scaled)) {
            continue;
        }
        Word remainder{};
        Word prefix{};
        if (!subtract_word(scaled, cost, remainder, context.limb_ops) ||
            !multiply_word(context.prefix, context.radix, prefix,
                           context.limb_ops) ||
            !add_small(prefix, digit, context.limb_ops)) {
            return false;
        }
        context.prefix = prefix;
        context.remainder = remainder;
        context.committed[context.precision++] =
            static_cast<std::uint8_t>(digit);
        ++context.digit_steps;
        return true;
    }
    return false;
}

inline bool refine_exact(void *opaque, unsigned target,
                         std::array<std::uint8_t, max_source_digits> &digits) {
    auto &context = *static_cast<Context *>(opaque);
    if (target == 0U || target > max_source_digits) {
        return false;
    }
    if (context.precision == 0U) {
        const auto square = context.whole * context.whole * context.denominator;
        if (square > context.numerator) {
            return false;
        }
        context.prefix[0] = context.whole;
        context.remainder[0] = context.numerator - square;
    }
    while (context.precision < target) {
        if (!root_digit(context)) {
            return false;
        }
    }
    digits = context.committed;
    return true;
}

inline bool refine(void *opaque, unsigned target,
                   std::array<std::uint8_t, max_source_digits> &digits) {
    if (target != first_refinement_digits &&
        target != middle_refinement_digits && target != max_source_digits) {
        return false;
    }
    return refine_exact(opaque, target, digits);
}
} // namespace number_compiler::native::certified_root
#endif
