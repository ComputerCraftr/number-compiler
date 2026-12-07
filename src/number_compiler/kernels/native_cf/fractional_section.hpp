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
constexpr u64 scale = u64{1} << 62U;
constexpr u64 pow3(unsigned n) {
    u64 x = 1;
    while (n != 0) {
        --n;
        x *= 3;
    }
    return x;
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
            for (unsigned b : {1U, 0U}) {
                const auto ni = (3 * innovation) + (u64(b) << ticks);
                const auto nl = std::max(3 * lower, ni);
                const auto nu =
                    std::min(3 * upper, (2 * ni) + (u64{1} << (ticks + 1)));
                if (2 * nl < nu) {
                    pending.at(count++) = {ticks + 1, ni, nl, nu};
                }
            }
        }
        unsigned j = 0;
        for (unsigned k = 0; k < index.size(); ++k) {
            const auto x = u64(k) << (62 - B);
            while (j + 1 < size && rows[j + 1].dlo <= x) {
                ++j;
            }
            index[k] = static_cast<std::uint16_t>(j);
        }
    }
    const Row *select(u64 lo, u64 hi) const {
        unsigned j = index[lo >> (62 - B)];
        while (j + 1 < size && rows[j + 1].dlo <= lo) {
            ++j;
        }
        const auto &r = rows[j];
        return lo >= r.dlo && hi <= r.dhi ? &r : nullptr;
    }
};
inline constexpr Atlas<12, 13, 256> a12{};
} // namespace fractional_section_detail
} // namespace number_compiler
#endif
#endif
