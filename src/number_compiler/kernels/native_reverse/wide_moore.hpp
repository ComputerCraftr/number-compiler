#ifndef NUMBER_COMPILER_NATIVE_WIDE_MOORE_HPP
#define NUMBER_COMPILER_NATIVE_WIDE_MOORE_HPP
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
constexpr U one = 0x0101010101010101ULL;
constexpr U ones(int n) {
    return n == 8 ? one : one & ((U(1) << static_cast<unsigned>(8 * n)) - 1);
}
// For length n: 2*k+p denotes k terminal EQ columns and a non-EQ
// reset, with p the EXIT polarity (the first reset, not necessarily last).
// 2*n is all-EQ transmission. Distinct IDs are separated by the change
// in the digit vector modulo 10, or by the response of the exit port.
constexpr ID identity(int n) { return ID(2 * n); }
constexpr bool transmits(int n, ID id) { return id == identity(n); }
constexpr int exit(int n, ID id, int inlet) {
    return transmits(n, id) ? inlet : id % 2;
}
constexpr U defect(int n, ID id) {
    if (transmits(n, id)) {
        return U(0) - (9 * ones(n));
    }
    int last = n - 1 - (id / 2);
    U bit = U(1) << static_cast<unsigned>(8 * last);
    U tail = ones(n) & ~(bit | (bit - 1));
    return bit - (9 * tail);
}
// Reset polarity changes only the exit function, not the Laurent delta.
// Store each of the n+1 distinct interval corrections once. A triangular
// index gives 45 machine words for all widths 0..8, with no invalid rows.
constexpr unsigned offset(int n) { return unsigned(n * (n + 1) / 2); }
constexpr auto compile() {
    std::array<U, 45> table{};
    for (int length = 0; length <= 8; ++length) {
        for (int k = 0; k <= length; ++k) {
            table[offset(length) + static_cast<unsigned>(k)] =
                defect(length, ID(2 * k));
        }
    }
    return table;
}
inline constexpr auto deltas = compile();
inline ID from_banks(U reset, U generate, int n) {
    if (reset == 0U) {
        return identity(n);
    }
    int tail = n - 1 - ((63 - std::countl_zero(reset)) / 8);
    return ID((2 * tail) +
              static_cast<int>((generate & (reset & (~reset + 1))) != 0));
}
} // namespace causal_add::wide::moore

#endif // NUMBER_COMPILER_NATIVE_WIDE_MOORE_HPP
