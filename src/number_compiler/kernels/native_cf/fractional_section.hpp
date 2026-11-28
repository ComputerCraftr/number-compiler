#pragma once
// Immutable bounded affine interval alphabet. Indexing data are execution
// coordinates, never semantic action IDs or a generated parity history.
#include <algorithm>
#include <array>
#include <cstdint>
#if defined(__SIZEOF_INT128__)
namespace number_compiler {
namespace fractional_section_detail {
using u64 = std::uint64_t;
using u128 = unsigned __int128;
constexpr u64 scale = u64{1} << 62;
constexpr u64 pow3(unsigned n) {
    u64 x = 1;
    while (n--)
        x *= 3;
    return x;
}
struct Row {
    u64 i, l, u, dlo, dhi;
};
template <unsigned N, unsigned B, unsigned Capacity> struct Atlas {
    static constexpr u64 gain = pow3(N), modulus = u64{1} << N;
    std::array<Row, Capacity> rows{};
    std::array<std::uint16_t, (1u << (B - 1)) + 1> index{};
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
            const auto [n, i, l, u] = pending[--count];
            if (n == N) {
                const auto dlo =
                    static_cast<u64>((u128(l) * scale + gain - 1) / gain);
                const auto dhi =
                    static_cast<u64>((u128(u) * scale) / (2 * gain));
                rows.at(size++) = {i, l, u, dlo, dhi};
                continue;
            }
            for (unsigned b : {1u, 0u}) {
                const auto ni = 3 * i + (u64(b) << n);
                const auto nl = std::max(3 * l, ni);
                const auto nu = std::min(3 * u, 2 * ni + (u64{1} << (n + 1)));
                if (2 * nl < nu) {
                    pending.at(count++) = {n + 1, ni, nl, nu};
                }
            }
        }
        unsigned j = 0;
        for (unsigned k = 0; k < index.size(); ++k) {
            const auto x = u64(k) << (62 - B);
            while (j + 1 < size && rows[j + 1].dlo <= x)
                ++j;
            index[k] = static_cast<std::uint16_t>(j);
        }
    }
    inline const Row *select(u64 lo, u64 hi) const {
        unsigned j = index[lo >> (62 - B)];
        while (j + 1 < size && rows[j + 1].dlo <= lo)
            ++j;
        const auto &r = rows[j];
        return lo >= r.dlo && hi <= r.dhi ? &r : nullptr;
    }
};
inline constexpr Atlas<12, 13, 256> a12{};
} // namespace fractional_section_detail
} // namespace number_compiler
#endif
