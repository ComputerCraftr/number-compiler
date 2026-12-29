#ifndef NUMBER_COMPILER_FRACTIONAL_SECTION_HPP
#define NUMBER_COMPILER_FRACTIONAL_SECTION_HPP
// Immutable bounded affine interval alphabet. Indexing data are execution
// coordinates, never semantic action IDs or a generated parity history.
#include "../native_common/unsigned_limbs.hpp"
#include <algorithm>
#include <array>
#include <cstdint>
#ifdef __SIZEOF_INT128__
namespace number_compiler {
namespace fractional_section_detail {
using u64 = std::uint64_t;
using u128 = native::DoubleLimb;
constexpr unsigned scale_bits = 62U;
constexpr u64 scale = u64{1} << scale_bits;
constexpr u64 pow3(unsigned exponent) {
    u64 value = 1;
    while (exponent != 0) {
        --exponent;
        value *= 3;
    }
    return value;
}
struct Row {
    u64 i, l, u, dlo, dhi;
};
template <unsigned N, unsigned B, unsigned Capacity> struct Atlas {
    static constexpr u64 gain = pow3(N), modulus = u64{1} << N;
    std::array<Row, Capacity> rows{};
    std::array<std::uint16_t, (1U << (B - 1)) + 1> index{};
    unsigned size = 0;
    struct State {
        unsigned ticks;
        u64 innovation, lower, upper;
    };
    constexpr Atlas() {
        std::array<State, N + 1> pending{};
        unsigned count = 1;
        pending[0] = {0, 0, 0, 1};
        while (count != 0) {
            const auto [ticks, innovation, lower, upper] = pending[--count];
            if (ticks == N) {
                const auto dlo =
                    static_cast<u64>(((u128(lower) * scale) + gain - 1) / gain);
                const auto dhi =
                    static_cast<u64>((u128(upper) * scale) / (u128{2} * gain));
                rows.at(size++) = {innovation, lower, upper, dlo, dhi};
                continue;
            }
            for (unsigned branch : {1U, 0U}) {
                const auto ni = (3 * innovation) + (u64(branch) << ticks);
                const auto nl = std::max(3 * lower, ni);
                const auto nu =
                    std::min(3 * upper, (2 * ni) + (u64{1} << (ticks + 1)));
                if (2 * nl < nu) {
                    pending.at(count++) = {ticks + 1, ni, nl, nu};
                }
            }
        }
        unsigned row_index = 0;
        for (unsigned index_value = 0; index_value < index.size();
             ++index_value) {
            const auto coordinate = u64(index_value) << (scale_bits - B);
            while (row_index + 1 < size &&
                   rows[row_index + 1].dlo <= coordinate) {
                ++row_index;
            }
            index[index_value] = static_cast<std::uint16_t>(row_index);
        }
    }
    const Row *select(u64 lo, u64 hi) const {
        unsigned row_index = index[lo >> (scale_bits - B)];
        while (row_index + 1 < size && rows[row_index + 1].dlo <= lo) {
            ++row_index;
        }
        const auto &row = rows[row_index];
        return lo >= row.dlo && hi <= row.dhi ? &row : nullptr;
    }
};
inline constexpr Atlas<12, 13, 256> a12{};
} // namespace fractional_section_detail
} // namespace number_compiler
#endif
#endif
