#ifndef NUMBER_COMPILER_NATIVE_COMMON_CERTIFIED_PI_HPP
#define NUMBER_COMPILER_NATIVE_COMMON_CERTIFIED_PI_HPP

#include "unsigned_limbs.hpp"
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <span>

namespace number_compiler::native::certified_pi {
using Word = Limbs<3>;
inline constexpr unsigned max_source_digits = 32U;
constexpr unsigned limb_bits = number_compiler::native::limb_width_bits;
constexpr unsigned division_chunk_bits = limb_bits / 2U;
constexpr std::uint64_t division_chunk_mask =
    std::numeric_limits<std::uint32_t>::max();
constexpr unsigned max_source_radix = 36U;
constexpr unsigned max_source_offset = 4095U;
constexpr unsigned enclosure_guard_digits = 8U;
constexpr unsigned first_atan_denominator = 5U;
constexpr unsigned second_atan_denominator = 239U;
constexpr unsigned first_atan_weight = 16U;
constexpr unsigned second_atan_weight = 4U;
constexpr unsigned octal_radix = 8U;
constexpr unsigned octal_digit_bits = 3U;
constexpr unsigned octal_digit_mask = octal_radix - 1U;
constexpr unsigned pi_integer_part = 3U;

struct Stats {
    unsigned divisions{};
    unsigned division_chunks{};
};
inline bool add_word(Word &left, const Word &right) {
    std::uint64_t carry = 0;
    for (std::size_t position = 0; position < left.size(); ++position) {
        left[position] = number_compiler::native::add(left[position],
                                                      right[position], carry);
    }
    return carry == 0;
}
inline bool subtract_word(Word &left, const Word &right) {
    std::uint64_t borrow = 0;
    for (std::size_t position = 0; position < left.size(); ++position) {
        left[position] = number_compiler::native::subtract(
            {left[position], right[position]}, borrow);
    }
    return borrow == 0;
}
inline bool multiply_small(Word &word, unsigned factor) {
    std::uint64_t carry = 0;
    for (auto &limb : word) {
        limb = number_compiler::native::multiply_add(limb, factor, carry);
    }
    return carry == 0;
}
inline unsigned bit_length(const Word &word) {
    for (std::size_t position = word.size(); position > 0; --position) {
        if (word[position - 1] != 0U) {
            return static_cast<unsigned>(limb_bits * (position - 1U)) +
                   static_cast<unsigned>(std::bit_width(word[position - 1]));
        }
    }
    return 0;
}
inline unsigned divide_small(Word &word, unsigned divisor, Stats &context) {
    unsigned remainder = 0;
    // Each 32-bit chunk keeps (remainder << 32) within uint64_t.
    for (std::size_t position = word.size(); position > 0; --position) {
        const std::uint64_t high =
            (static_cast<std::uint64_t>(remainder) << division_chunk_bits) |
            (word[position - 1] >> division_chunk_bits);
        const auto high_quotient = high / divisor;
        remainder = static_cast<unsigned>(high % divisor);
        const std::uint64_t low =
            (static_cast<std::uint64_t>(remainder) << division_chunk_bits) |
            (word[position - 1] & division_chunk_mask);
        const auto low_quotient = low / divisor;
        remainder = static_cast<unsigned>(low % divisor);
        word[position - 1] =
            (high_quotient << division_chunk_bits) | low_quotient;
        context.division_chunks += 2U;
    }
    ++context.divisions;
    return remainder;
}
inline bool increment(Word &word) {
    Word one{1U, 0U, 0U};
    return add_word(word, one);
}

struct Bounds {
    Word lower{};
    Word upper{};
};

inline bool atan_bounds(unsigned divisor, const Word &scale, Bounds &bounds,
                        Stats &context, unsigned &cost) {
    Word quotient = scale;
    bool sticky = divide_small(quotient, divisor, context) != 0U;
    Word power{divisor, 0U, 0U};
    unsigned index = 0;
    while (true) {
        const unsigned odd = (2U * index) + 1U;
        Word term = quotient;
        const bool remainder = divide_small(term, odd, context) != 0U || sticky;
        if (bit_length(term) == 0U) {
            break;
        }
        cost += bit_length(scale) + bit_length(power) + 1U;
        Word ceiling = term;
        if (remainder && !increment(ceiling)) {
            return false;
        }
        if ((index & 1U) != 0U) {
            if (!subtract_word(bounds.lower, ceiling) ||
                !subtract_word(bounds.upper, term)) {
                return false;
            }
        } else if (!add_word(bounds.lower, term) ||
                   !add_word(bounds.upper, ceiling)) {
            return false;
        }
        ++index;
        Word next = quotient;
        const bool first = divide_small(next, divisor, context) != 0U;
        const bool second = divide_small(next, divisor, context) != 0U;
        if (bit_length(next) == 0U) {
            break;
        }
        sticky = sticky || first || second;
        quotient = next;
        if (!multiply_small(power, divisor * divisor)) {
            return false;
        }
    }
    if ((index & 1U) != 0U) {
        Word one{1U, 0U, 0U};
        return subtract_word(bounds.lower, one);
    }
    return increment(bounds.upper);
}

// Calculate one extra-eight-digit directed enclosure, for any radix that
// fits this fixed limb envelope. Ambiguous or overflowing cases decline.
inline bool floor(unsigned offset, unsigned radix, unsigned digits,
                  Word &result, unsigned &cost, Stats &total) {
    Stats stats{};
    if (radix < 2U || radix > max_source_radix || digits > max_source_digits ||
        offset > max_source_offset) {
        return false;
    }
    Word scale{1U, 0U, 0U};
    for (unsigned position = 0; position < digits + enclosure_guard_digits;
         ++position) {
        if (!multiply_small(scale, radix)) {
            return false;
        }
    }
    cost = (static_cast<unsigned>(std::bit_width(radix - 1U)) *
            (digits + enclosure_guard_digits)) +
           static_cast<unsigned>(std::bit_width(offset)) + 1U;
    Bounds five{};
    Bounds two_three_nine{};
    if (!atan_bounds(first_atan_denominator, scale, five, stats, cost) ||
        !atan_bounds(second_atan_denominator, scale, two_three_nine, stats,
                     cost) ||
        !multiply_small(five.lower, first_atan_weight) ||
        !multiply_small(five.upper, first_atan_weight) ||
        !multiply_small(two_three_nine.lower, second_atan_weight) ||
        !multiply_small(two_three_nine.upper, second_atan_weight) ||
        !subtract_word(five.lower, two_three_nine.upper) ||
        !subtract_word(five.upper, two_three_nine.lower)) {
        return false;
    }
    Word anchor = scale;
    if (!multiply_small(anchor, offset) || !add_word(five.lower, anchor) ||
        !add_word(five.upper, anchor)) {
        return false;
    }
    for (unsigned position = 0; position < enclosure_guard_digits; ++position) {
        divide_small(five.lower, radix, stats);
        divide_small(five.upper, radix, stats);
    }
    if (five.lower != five.upper) {
        return false;
    }
    constexpr unsigned limit = std::numeric_limits<unsigned>::max();
    if (total.divisions > limit - stats.divisions ||
        total.division_chunks > limit - stats.division_chunks) {
        return false;
    }
    total.divisions += stats.divisions;
    total.division_chunks += stats.division_chunks;
    result = five.lower;
    return true;
}
// Convert an already checked floor without issuing another source request.
template <typename Byte>
inline void extract_digits(Word &word, unsigned radix, std::span<Byte> digits,
                           Stats &stats) {
    for (std::size_t position = digits.size(); position > 0; --position) {
        digits[position - 1U] =
            static_cast<Byte>(divide_small(word, radix, stats));
    }
}

struct SourceContext {
    const unsigned offset;
    const unsigned radix{octal_radix};
    unsigned precision{};
    unsigned source_cost{};
    unsigned refinements{};
    Stats stats{};
    std::array<unsigned, max_source_digits + 1U> costs{};
    std::array<bool, max_source_digits + 1U> present{};
    std::array<std::uint8_t, max_source_digits> committed{};
};

inline unsigned octal_digit(const Word &word, unsigned bit) {
    const auto limb = bit / limb_bits;
    const auto offset = bit % limb_bits;
    std::uint64_t value = word[limb] >> offset;
    if (offset > limb_bits - octal_digit_bits && limb + 1U < word.size()) {
        value |= word[limb + 1U] << (limb_bits - offset);
    }
    return static_cast<unsigned>(value & octal_digit_mask);
}

// The caller supplies each demanded precision; no future prefix is issued.
inline bool refine(SourceContext &context, unsigned target,
                   std::array<std::uint8_t, max_source_digits> &digits) {
    if (target > max_source_digits) {
        return false;
    }
    if (context.present[target]) {
        context.source_cost = context.costs[target];
        digits = context.committed;
        return true;
    }
    auto proposal = digits;
    Word value{};
    unsigned cost = 0;
    if (!floor(context.offset, context.radix, target, value, cost,
               context.stats)) {
        return false;
    }
    if (context.radix == octal_radix) {
        for (unsigned position = 0; position < target; ++position) {
            proposal[position] = static_cast<std::uint8_t>(octal_digit(
                value, octal_digit_bits * (target - 1U - position)));
        }
    } else {
        extract_digits(value, context.radix,
                       std::span<std::uint8_t>(proposal.data(), target),
                       context.stats);
        if (value != Word{context.offset + pi_integer_part, 0U, 0U}) {
            return false;
        }
    }
    for (unsigned position = 0;
         position < target && position < context.precision; ++position) {
        if (context.committed[position] != proposal[position]) {
            return false;
        }
    }
    if (target > context.precision) {
        context.committed = proposal;
        context.precision = target;
    } else if (target == 0U &&
               value != Word{context.offset + pi_integer_part, 0U, 0U}) {
        return false;
    }
    digits = proposal;
    context.source_cost = cost;
    context.costs[target] = cost;
    context.present[target] = true;
    ++context.refinements;
    return true;
}
} // namespace number_compiler::native::certified_pi
#endif
