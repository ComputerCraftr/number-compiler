#ifndef NUMBER_COMPILER_CF_LUCAS_SEPARATOR_HPP
#define NUMBER_COMPILER_CF_LUCAS_SEPARATOR_HPP

// A finite contraction for nine adjacent closing columns with six free low
// bits and three zero high bits. Its two interfaces each have 5^5 values.
// It is an arithmetic face, not an array indexed by physical source time.
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__)) &&        \
    !defined(_MSC_VER)
#include <immintrin.h>
#include <memory>
#define NC_CF_VECTOR_SEPARATOR 1
#define NC_CF_BYTE_PERMUTE                                                     \
    __attribute__((target("avx512f,avx512bw,avx512vbmi,popcnt")))

namespace number_compiler::cf_lucas {
using Byte = std::uint8_t;
inline constexpr unsigned base5 = 3125;
inline constexpr unsigned boundary = 32;
struct alignas(64) Slice {
    Byte lane[64];
};
struct LowMap {
    Slice left[6], right[6];
};
struct Separator {
    // Two adjoint coefficients for each residue. A duplicate 31-residue
    // collar allows a wrap without taking any modular steps in the join.
    Byte adjoint[6][base5 + boundary - 1][2];
    LowMap low[base5 / 5];
};

// Read the two outputs with a one-digit stagger. The left point already
// includes the lowest digit mod 5, the right still needs floor(digit/2).
// At the far side only the left point consumes the top digit.
// E(x)=y iff the two continuations agree. For a new low digit d,
// E_new = pi[floor(d/2)]^-1 E pi[d mod 5].
inline void build_adjoint(Separator &table, Work &work) {
    constexpr unsigned extent = 2 * base5;
    work.charge(6 * 5 + 6 + (7 + 63 + 625 + extent) * 19 + base5 * 14 +
                6 * (boundary - 1));
    std::array<Perm, 5> inverse{};
    for (unsigned d = 0; d < 5; ++d)
        for (unsigned p = 0; p < 6; ++p)
            inverse[d][digits.ports[d][p]] = p;
    auto maps = std::make_unique_for_overwrite<Perm[]>(extent);
    maps[0] = digits.ports[0]; // 0..6249 with a leading zero in five places
    for (unsigned size : {7U, 63U, 625U, extent}) {
        for (unsigned pos = size; pos > 0; --pos) {
            unsigned z = pos - 1, d = z % 10;
            Perm prior = maps[z / 10];
            for (unsigned x = 0; x < 6; ++x)
                maps[z][x] = inverse[d / 2][prior[digits.ports[d % 5][x]]];
        }
    }
    // z = (H-k)/32 (mod 3125). Index by H-k to make the
    // backward coefficient a sliding window on the same cyclic atlas.
    for (unsigned z = 0; z < base5; ++z) {
        unsigned slot = (boundary * z) % base5 + boundary - 1;
        for (unsigned x = 0; x < 6; ++x) {
            auto &pair = table.adjoint[x][slot];
            pair[0] = static_cast<Byte>(maps[z][x]);
            pair[1] = static_cast<Byte>(maps[z + base5][x]);
        }
    }
    for (auto &row : table.adjoint)
        for (unsigned j = 0; j < boundary - 1; ++j) {
            row[j][0] = row[j + base5][0];
            row[j][1] = row[j + base5][1];
        }
}

// In L+3125*k, digit j changes only when L crosses a multiple of
// gcd(3125,10^j)=5^j. Its complete digit factor needs 32 columns, shared
// across all incoming points. Keep the period-ten units factor at the join.
NC_CF_BYTE_PERMUTE inline void build_low(Separator &table, Work &work) {
    constexpr unsigned offsets[] = {0, 0, 625, 750, 775};
    constexpr unsigned steps[] = {1, 5, 25, 125, 625};
    constexpr unsigned sizes[] = {10, 625, 125, 25, 5};
    constexpr unsigned count = 780;
    // Each digit lane costs a quotient/residue, two port indices and a
    // write pair. Each SIMD lookup step is one add and one byte permutation.
    work.charge(128 + count * boundary * 5 +
                (base5 / 5) * (8 + 6 * (1 + 2 * 4 + 4)));
    Slice indices[count], alphabet{}, left{}, right{};
    for (unsigned p = 0; p < 6; ++p) {
        for (unsigned d = 0; d < 5; ++d)
            alphabet.lane[6 * d + p] = static_cast<Byte>(digits.ports[d][p]);
    }
    for (unsigned k = 0; k < boundary; ++k) {
        left.lane[2 * k] = left.lane[2 * k + 1] = static_cast<Byte>(k);
        right.lane[2 * k] = right.lane[2 * k + 1] =
            static_cast<Byte>(k + boundary);
    }
    for (unsigned j = 1, place = 10; j < 5; ++j, place *= 10)
        for (unsigned s = 0; s < sizes[j]; ++s) {
            auto &row = indices[offsets[j] + s];
            for (unsigned i = 0; i < boundary; ++i) {
                unsigned k = boundary - 1 - i;
                unsigned d = ((steps[j] * s + base5 * k) / place) % 10;
                row.lane[i] = static_cast<Byte>(6 * (d % 5));
                row.lane[i + boundary] = static_cast<Byte>(6 * (d / 2));
            }
        }
    const auto lut = _mm512_load_si512(&alphabet);
    const auto l = _mm512_load_si512(&left), r = _mm512_load_si512(&right);
    for (unsigned s = 0; s < base5 / 5; ++s) {
        __m512i idx[4];
        for (unsigned j = 1; j < 5; ++j)
            idx[j - 1] =
                _mm512_load_si512(&indices[offsets[j] + 5 * s / steps[j]]);
        for (unsigned p = 0; p < 6; ++p) {
            auto v = _mm512_set1_epi8(static_cast<char>(p));
            for (auto x : idx)
                v = _mm512_permutexvar_epi8(_mm512_add_epi8(v, x), lut);
            _mm512_store_si512(&table.low[s].left[p],
                               _mm512_permutexvar_epi8(l, v));
            _mm512_store_si512(&table.low[s].right[p],
                               _mm512_permutexvar_epi8(r, v));
        }
    }
}

NC_CF_BYTE_PERMUTE inline U contract_separator(const CountTable &states,
                                               Work &work) {
    // C=L+3125 H.  C+5^10 t = (L+3125 k) + 10^5 z.
    // Eliminating t in [0,64) gives exactly 0<=k<32 and
    // z=(H-k)/32 mod 3125, with both z and z+3125 present once.
    // Every join contracts precomputed point maps against that adjoint.
    auto table = std::make_unique_for_overwrite<Separator>();
    build_adjoint(*table, work);
    build_low(*table, work);
    work.charge(states.size() * 27);
    U result = 0;
    for (const auto &entry : states) {
        auto c = static_cast<unsigned>(entry.first.carry[0]);
        unsigned lo = c % base5, hi = c / base5, p = entry.first.point;
        const auto &map = table->low[lo / 5];
        const auto x = _mm512_load_si512(&map.left[p / 6]);
        // k runs from 31 down to zero with two lifts per coordinate.
        // Only the forward right point needs this first staggered digit.
        const auto even = digits.ports[(lo % 10) / 2][p % 6];
        const auto odd = digits.ports[((lo + 5) % 10) / 2][p % 6];
        const auto y =
            _mm512_mask_loadu_epi8(_mm512_load_si512(&map.right[even]),
                                   0x3333333333333333ULL, &map.right[odd]);
        auto image = _mm512_loadu_si512(&table->adjoint[0][hi]);
        for (unsigned i = 1; i < 6; ++i) {
            auto mask = _mm512_cmpeq_epi8_mask(
                x, _mm512_set1_epi8(static_cast<char>(i)));
            image = _mm512_mask_loadu_epi8(image, mask, &table->adjoint[i][hi]);
        }
        const U hits = std::popcount(_mm512_cmpneq_epi8_mask(image, y));
        add_count(result, hits * entry.second);
    }
    work.peak = std::max<U>(work.peak, 2 * base5);
    work.separator_joins = states.size();
    work.stages += 9;
    return result;
}

inline bool separator_available() {
    return __builtin_cpu_supports("avx512vbmi") &&
           __builtin_cpu_supports("avx512bw") &&
           __builtin_cpu_supports("popcnt");
}

inline bool use_separator(const CountTable &states, Work &work) {
    // The native reservation covers two dictionaries with at least 48
    // words per mode. Keep the temporary atlas in the unused second half.
    if (work.cap < 8192 || states.size() < 2048 || !separator_available())
        return false;
    static_assert(sizeof(Separator) + 2 * base5 * sizeof(Perm) + 65536 <
                  8192 * 48 * 8);
    work.charge(states.size());
    for (const auto &entry : states)
        if (entry.first.carry[0] >= base5 * base5)
            return false;
    return true;
}
} // namespace number_compiler::cf_lucas
#undef NC_CF_BYTE_PERMUTE
#endif
#endif
