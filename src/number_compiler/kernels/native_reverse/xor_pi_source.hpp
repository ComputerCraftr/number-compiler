#ifndef NUMBER_COMPILER_NATIVE_REVERSE_XOR_PI_SOURCE_HPP
#define NUMBER_COMPILER_NATIVE_REVERSE_XOR_PI_SOURCE_HPP

#include "../native_common/certified_pi.hpp"
#include "xor_rational_query.hpp"
#include <array>
#include <cstdint>

namespace xor_pi_source {
using number_compiler::native::certified_pi::Stats;
using number_compiler::native::certified_pi::Word;
struct Context {
    unsigned offset;
    unsigned precision{};
    unsigned source_cost{};
    unsigned refinements{};
    Stats stats{};
    std::array<unsigned, 33> costs{};
    std::array<bool, 33> present{};
    std::array<std::uint8_t, xor_rational_query::max_digits> committed{};
};
inline unsigned octet(const Word &word, unsigned bit) {
    const auto limb = bit / 64U;
    const auto offset = bit % 64U;
    std::uint64_t value = word[limb] >> offset;
    if (offset > 61U && limb + 1U < word.size()) {
        value |= word[limb + 1U] << (64U - offset);
    }
    return static_cast<unsigned>(value & 7U);
}
inline bool
refine(void *opaque, unsigned target,
       std::array<std::uint8_t, xor_rational_query::max_digits> &digits) {
    auto &context = *static_cast<Context *>(opaque);
    if (target != 0U && target != 8U && target != 16U && target != 32U) {
        return false;
    }
    if (context.present[target]) {
        context.source_cost = context.costs[target];
        digits = context.committed;
        return true;
    }
    Word value{};
    unsigned cost = 0;
    if (!number_compiler::native::certified_pi::floor(
            context.offset, 8U, target, value, cost, context.stats)) {
        return false;
    }
    for (unsigned position = 0; position < target; ++position) {
        const auto digit = static_cast<std::uint8_t>(
            octet(value, 3U * (target - 1U - position)));
        if (position < context.precision &&
            context.committed[position] != digit) {
            return false;
        }
        digits[position] = digit;
    }
    if (target != 0U) {
        context.committed = digits;
        context.precision = target;
    } else if (value != Word{context.offset + 3U, 0U, 0U}) {
        return false;
    }
    context.source_cost = cost;
    context.costs[target] = cost;
    context.present[target] = true;
    ++context.refinements;
    return true;
}
inline unsigned precision_cost(void *opaque) {
    return static_cast<Context *>(opaque)->source_cost;
}
} // namespace xor_pi_source
#endif
