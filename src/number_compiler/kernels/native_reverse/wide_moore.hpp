#ifndef NUMBER_COMPILER_NATIVE_WIDE_MOORE_HPP
#define NUMBER_COMPILER_NATIVE_WIDE_MOORE_HPP
#include "../native_common/bitplane_word.hpp"
#include <array>
#include <bit>
#include <cstdint>

// Canonical weighted right congruence for a directional decimal block.
// The source guard resolves the first-tick reverse inlet. Only the second
// reverse inlet remains free. The exact zero-inlet lane word is a weight,
// not part of the residual ID. IDs depend on no occurrence or history.
namespace causal_add::wide::moore {
using U = std::uint64_t;
using ID = std::uint8_t;
constexpr U decimal_max = 9;
constexpr int lane_bits = bitplane_word::bits_per_byte;
constexpr int max_lanes = bitplane_word::bytes_per_word;
constexpr int highest_bit = bitplane_word::word_bits - 1;
constexpr U ones(int lanes) {
    return bitplane_word::byte_lane_ones(static_cast<unsigned>(lanes));
}
// For length n: 2*k+p denotes k terminal EQ columns and a non-EQ
// reset, with p the EXIT polarity (the first reset, not necessarily last).
// 2*n is all-EQ transmission. Distinct IDs are separated by the change
// in the digit vector modulo 10, or by the response of the exit port.
constexpr ID identity(int lanes) { return ID(2 * lanes); }
constexpr bool transmits(int lanes, ID id) { return id == identity(lanes); }
constexpr int exit(int lanes, ID id, int inlet) {
    return transmits(lanes, id) ? inlet : id % 2;
}
constexpr U defect(int lanes, ID id) {
    if (transmits(lanes, id)) {
        return U(0) - (decimal_max * ones(lanes));
    }
    int last = lanes - 1 - (id / 2);
    U bit = U(1) << static_cast<unsigned>(lane_bits * last);
    U tail = ones(lanes) & ~(bit | (bit - 1));
    return bit - (decimal_max * tail);
}
// Reset polarity changes only the exit function, not the Laurent delta.
// Store each of the n+1 distinct interval corrections once. A triangular
// index gives 45 machine words for all widths 0..8, with no invalid rows.
constexpr unsigned offset(int lanes) {
    return unsigned(lanes * (lanes + 1) / 2);
}
constexpr auto compile() {
    std::array<U, offset(max_lanes + 1)> table{};
    for (int length = 0; length <= max_lanes; ++length) {
        for (int terminal_columns = 0; terminal_columns <= length;
             ++terminal_columns) {
            table[offset(length) + static_cast<unsigned>(terminal_columns)] =
                defect(length, ID(2 * terminal_columns));
        }
    }
    return table;
}
inline constexpr auto deltas = compile();
struct Banks {
    U reset;
    U generate;
};
inline ID from_banks(Banks banks, int lanes) {
    const auto [reset, generate] = banks;
    if (reset == 0U) {
        return identity(lanes);
    }
    int tail =
        lanes - 1 - ((highest_bit - std::countl_zero(reset)) / lane_bits);
    return ID((2 * tail) +
              static_cast<int>((generate & (reset & (~reset + 1))) != 0));
}
} // namespace causal_add::wide::moore

#endif // NUMBER_COMPILER_NATIVE_WIDE_MOORE_HPP
