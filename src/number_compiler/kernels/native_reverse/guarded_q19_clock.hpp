#ifndef NUMBER_COMPILER_GUARDED_Q19_CLOCK_HPP
#define NUMBER_COMPILER_GUARDED_Q19_CLOCK_HPP

#include "pair_half_kick.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <span>

namespace causal_add::guarded_clock {
constexpr std::size_t collar_limit = 8;

// A non-EQ pair fixes the returning carry for every column outside it.
// After a birth the high digit shifts inward and the outer seam contributes 1.
inline int four(std::span<const std::uint32_t> half) {
    std::array<int, collar_limit> sums{};
    std::array<int, collar_limit> low{};
    std::array<int, collar_limit> high{};
    auto count = std::min(half.size(), sums.size());
    for (std::size_t index = 0; index < count; ++index) {
        if (half[index] > phase::maximum_sum) {
            return -1;
        }
        sums[index] = static_cast<int>(half[index]);
    }
    unsigned word = 0;
    for (int tick = 0; tick < 4; ++tick) {
        auto end = count;
        while (end > 0 && sums[end - 1] == phase::equal_sum) {
            --end;
        }
        if (end == 0) {
            return -1;
        }
        const auto reset = end - 1;
        int carry = static_cast<int>(sums[reset] > phase::equal_sum);
        for (auto position = reset; position > 0; --position) {
            high[position - 1] = phase::digit(sums[position - 1], carry);
            carry = phase::carry(sums[position - 1], carry);
        }
        const int birth = carry;
        word |= static_cast<unsigned>(birth) << static_cast<unsigned>(tick);
        if (tick < 3) {
            count = reset + static_cast<std::size_t>(birth);
            carry = 0;
            for (std::size_t position = 0; position < count; ++position) {
                low[position] = phase::digit(sums[position], carry);
                carry = phase::carry(sums[position], carry);
            }
            for (std::size_t position = 0; position < count; ++position) {
                sums[position] =
                    low[position] +
                    ((birth != 0 && position == 0)
                         ? 1
                         : high[position - static_cast<std::size_t>(birth)]);
            }
        }
    }
    return static_cast<int>(word);
}
} // namespace causal_add::guarded_clock
#endif // NUMBER_COMPILER_GUARDED_Q19_CLOCK_HPP
