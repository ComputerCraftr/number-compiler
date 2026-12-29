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
constexpr unsigned max_source_digits = certified_pi::max_source_digits;
constexpr unsigned source_slots = max_source_digits + 1U;
constexpr unsigned default_radix = 8U;
constexpr unsigned max_source_radix = 16U;
constexpr unsigned max_factorial_order = 64U;
constexpr unsigned first_refinement_digits = 8U;
constexpr unsigned middle_refinement_digits = 16U;
constexpr unsigned e_integer_part = 2U;
using Digits = std::array<std::uint8_t, max_source_digits>;

// Exact factorial enclosures, bounded by the same three-limb arithmetic as pi.
struct Context {
    unsigned offset;
    unsigned radix{default_radix};
    unsigned source_cost{};
    unsigned refinements{};
    unsigned factorial_steps{};
    unsigned limb_operations{};
    certified_pi::Stats stats{};
    std::array<bool, source_slots> present{};
    std::array<unsigned, source_slots> costs{};
    std::array<certified_pi::Word, source_slots> floors{};
    std::array<Digits, source_slots> digits{};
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

struct DigitWork {
    unsigned &digit;
    unsigned &operations;
};

// For rem < denominator, add rem exactly radix times while reducing after
// each addition. Comparing to denominator-rem prevents an overflowing sum.
inline bool scale_remainder(certified_pi::Word &remainder,
                            const certified_pi::Word &denominator,
                            unsigned radix, const DigitWork &work) {
    auto gap = denominator;
    ++work.operations;
    if (!certified_pi::subtract_word(gap, remainder)) {
        return false;
    }
    certified_pi::Word accumulated{};
    work.digit = 0U;
    for (unsigned index = 0U; index < radix; ++index) {
        ++work.operations;
        if (less(accumulated, gap)) {
            ++work.operations;
            if (!certified_pi::add_word(accumulated, remainder)) {
                return false;
            }
        } else {
            ++work.operations;
            if (!certified_pi::subtract_word(accumulated, gap)) {
                return false;
            }
            ++work.digit;
        }
    }
    remainder = accumulated;
    return work.digit < radix;
}

struct QuotientInput {
    const certified_pi::Word &partial;
    const certified_pi::Word &factorial;
    unsigned radix;
    unsigned places;
    certified_pi::Word &quotient;
    certified_pi::Word &remainder;
    unsigned &operations;
};

inline bool scaled_factorial_quotient(const QuotientInput &input) {
    input.remainder = input.partial;
    input.operations += 2U;
    if (!certified_pi::subtract_word(input.remainder, input.factorial) ||
        !certified_pi::subtract_word(input.remainder, input.factorial)) {
        return false;
    }
    ++input.operations;
    if (!less(input.remainder, input.factorial)) {
        return false;
    }
    input.quotient = certified_pi::Word{e_integer_part, 0U, 0U};
    for (unsigned index = 0U; index < input.places; ++index) {
        unsigned digit = 0U;
        if (!scale_remainder(input.remainder, input.factorial, input.radix,
                             {digit, input.operations})) {
            return false;
        }
        const certified_pi::Word addend{digit, 0U, 0U};
        input.operations += 2U;
        if (!certified_pi::multiply_small(input.quotient, input.radix) ||
            !certified_pi::add_word(input.quotient, addend)) {
            return false;
        }
    }
    return true;
}

struct RefinementWork {
    certified_pi::Word scale{1U, 0U, 0U};
    certified_pi::Word anchor{};
    certified_pi::Word floor{};
    certified_pi::Stats stats{};
    unsigned operations{};
    unsigned cost{};
    unsigned order{1U};
};

inline bool prepare_scale(const Context &context, unsigned target,
                          RefinementWork &work) {
    for (unsigned index = 0; index < target; ++index) {
        if (!certified_pi::multiply_small(work.scale, context.radix)) {
            return false;
        }
        ++work.operations;
    }
    const unsigned offset_bits =
        static_cast<unsigned>(std::bit_width(context.offset));
    const unsigned scale_bits = certified_pi::bit_length(work.scale);
    work.cost =
        (static_cast<unsigned>(std::bit_width(context.radix - 1U)) * target) +
        (offset_bits == 0U ? 1U : offset_bits) + 1U + offset_bits + scale_bits +
        1U;
    work.anchor = work.scale;
    if (!certified_pi::multiply_small(work.anchor, context.offset)) {
        return false;
    }
    ++work.operations;
    return true;
}

struct QuotientWork {
    certified_pi::Word quotient{};
    certified_pi::Word remainder{};
};

struct FactorialState {
    certified_pi::Word factorial{1U, 0U, 0U};
    certified_pi::Word partial{e_integer_part, 0U, 0U};
};

inline bool compute_quotient(const Context &context, unsigned target,
                             const FactorialState &state, RefinementWork &work,
                             QuotientWork &result) {
    certified_pi::Word numerator = state.partial;
    bool numerator_fits = true;
    for (unsigned index = 0; index < target; ++index) {
        ++work.operations;
        if (!certified_pi::multiply_small(numerator, context.radix)) {
            numerator_fits = false;
            break;
        }
    }
    if (!numerator_fits) {
        return scaled_factorial_quotient({
            state.partial,
            state.factorial,
            context.radix,
            target,
            result.quotient,
            result.remainder,
            work.operations,
        });
    }
    result.quotient = numerator;
    for (unsigned divisor = 2U; divisor <= work.order; ++divisor) {
        certified_pi::divide_small(result.quotient, divisor, work.stats);
    }
    auto product = result.quotient;
    for (unsigned divisor = 2U; divisor <= work.order; ++divisor) {
        ++work.operations;
        if (!certified_pi::multiply_small(product, divisor)) {
            return false;
        }
    }
    result.remainder = numerator;
    ++work.operations;
    return certified_pi::subtract_word(result.remainder, product);
}

inline bool enclosure_result(const FactorialState &state,
                             const QuotientWork &quotient, RefinementWork &work,
                             bool &enclosed) {
    // order*remainder + scale < order*factorial iff
    // scale < order*(factorial-remainder). An overflowing product is
    // strictly larger than the already bounded scale.
    auto gap = state.factorial;
    ++work.operations;
    if (!certified_pi::subtract_word(gap, quotient.remainder)) {
        return false;
    }
    ++work.operations;
    const bool gap_fits = certified_pi::multiply_small(gap, work.order);
    enclosed = !gap_fits;
    if (gap_fits) {
        ++work.operations;
        enclosed = less(work.scale, gap);
    }
    if (enclosed) {
        work.floor = work.anchor;
        ++work.operations;
        return certified_pi::add_word(work.floor, quotient.quotient);
    }
    return true;
}

inline bool factorial_floor(const Context &context, unsigned target,
                            RefinementWork &work) {
    const unsigned scale_bits = certified_pi::bit_length(work.scale);
    FactorialState state;
    for (; work.order <= max_factorial_order; ++work.order) {
        work.cost += scale_bits + certified_pi::bit_length(state.partial) +
                     certified_pi::bit_length(state.factorial) +
                     static_cast<unsigned>(std::bit_width(work.order));
        QuotientWork quotient;
        if (!compute_quotient(context, target, state, work, quotient)) {
            return false;
        }
        bool enclosed = false;
        if (!enclosure_result(state, quotient, work, enclosed)) {
            return false;
        }
        if (enclosed) {
            break;
        }
        work.operations += 3U;
        if (work.order == max_factorial_order ||
            !certified_pi::multiply_small(state.factorial, work.order + 1U) ||
            !certified_pi::multiply_small(state.partial, work.order + 1U) ||
            !certified_pi::increment(state.partial)) {
            return false;
        }
    }
    return true;
}

inline bool consistent_prefix(const Context &context, unsigned target,
                              const Digits &proposal) {
    for (unsigned previous = 1U; previous <= max_source_digits; ++previous) {
        if (context.present[previous]) {
            const unsigned shared = previous < target ? previous : target;
            for (unsigned index = 0; index < shared; ++index) {
                if (proposal[index] != context.digits[previous][index]) {
                    return false;
                }
            }
        }
    }
    return true;
}

inline bool publish(Context &context, unsigned target, Digits &digits,
                    RefinementWork &work) {
    Digits proposal{};
    const auto issued_floor = work.floor;
    certified_pi::extract_digits(
        work.floor, context.radix,
        std::span<std::uint8_t>(proposal.data(), target), work.stats);
    if (work.floor !=
            certified_pi::Word{context.offset + e_integer_part, 0U, 0U} ||
        !consistent_prefix(context, target, proposal)) {
        return false;
    }
    constexpr auto limit = std::numeric_limits<unsigned>::max();
    if (context.stats.divisions > limit - work.stats.divisions ||
        context.stats.division_chunks > limit - work.stats.division_chunks ||
        context.factorial_steps > limit - work.order ||
        context.limb_operations > limit - work.operations) {
        return false;
    }
    context.stats.divisions += work.stats.divisions;
    context.stats.division_chunks += work.stats.division_chunks;
    context.factorial_steps += work.order;
    context.limb_operations += work.operations;
    context.source_cost = work.cost;
    context.costs[target] = work.cost;
    context.present[target] = true;
    context.floors[target] = issued_floor;
    context.digits[target] = proposal;
    ++context.refinements;
    digits = proposal;
    return true;
}

inline bool refine_exact(void *opaque, unsigned target, Digits &digits) {
    auto &context = *static_cast<Context *>(opaque);
    if (context.offset > certified_pi::max_source_offset ||
        context.radix < 2U || context.radix > max_source_radix ||
        target > max_source_digits) {
        return false;
    }
    if (context.present[target]) {
        context.source_cost = context.costs[target];
        digits = context.digits[target];
        return true;
    }
    RefinementWork work;
    return prepare_scale(context, target, work) &&
           factorial_floor(context, target, work) &&
           publish(context, target, digits, work);
}

inline bool refine(void *opaque, unsigned target, Digits &digits) {
    if (target != 0U && target != first_refinement_digits &&
        target != middle_refinement_digits && target != max_source_digits) {
        return false;
    }
    return refine_exact(opaque, target, digits);
}
inline unsigned cost(void *opaque) {
    return static_cast<Context *>(opaque)->source_cost;
}
} // namespace number_compiler::native::certified_e
#endif
