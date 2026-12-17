#ifndef NUMBER_COMPILER_CF_LUCAS_SEPARATOR_HPP
#define NUMBER_COMPILER_CF_LUCAS_SEPARATOR_HPP

// A finite contraction for nine adjacent closing columns with six free low
// bits and three zero high bits. Its two interfaces each have 5^5 values.
// It is an arithmetic face, not an array indexed by physical source time.
#include "lucas_domain.hpp"
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <utility>
#if defined(__SIZEOF_INT128__) &&                                              \
    (defined(__x86_64__) || defined(__aarch64__)) &&                           \
    (defined(__GNUC__) || defined(__clang__)) && !defined(_MSC_VER)
#ifdef __x86_64__
#include <immintrin.h>
#else
#include <arm_neon.h>
#endif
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
    constexpr unsigned extent = 2UL * base5;
    work.charge((6 * 5) + 6 + ((7 + 63 + 625 + extent) * 19) + (base5 * 14) +
                (6 * (boundary - 1)));
    std::array<Perm, 5> inverse{};
    for (unsigned digit = 0; digit < 5; ++digit) {
        for (unsigned port = 0; port < 6; ++port) {
            inverse[digit][digits.ports[digit][port]] = port;
        }
    }
    auto maps = std::make_unique_for_overwrite<Perm[]>(extent);
    maps[0] = digits.ports[0]; // 0..6249 with a leading zero in five places
    for (unsigned size : {7U, 63U, 625U, extent}) {
        for (unsigned pos = size; pos > 0; --pos) {
            unsigned residue = pos - 1, digit = residue % 10;
            Perm prior = maps[residue / 10];
            for (unsigned source = 0; source < 6; ++source) {
                maps[residue][source] =
                    inverse[digit / 2][prior[digits.ports[digit % 5][source]]];
            }
        }
    }
    // z = (H-k)/32 (mod 3125). Index by H-k to make the
    // backward coefficient a sliding window on the same cyclic atlas.
    for (unsigned residue = 0; residue < base5; ++residue) {
        unsigned slot = ((boundary * residue) % base5) + boundary - 1;
        for (unsigned source = 0; source < 6; ++source) {
            auto &pair = table.adjoint[source][slot];
            pair[0] = static_cast<Byte>(maps[residue][source]);
            pair[1] = static_cast<Byte>(maps[residue + base5][source]);
        }
    }
    for (auto &row : table.adjoint) {
        for (unsigned column = 0; column < boundary - 1; ++column) {
            row[column][0] = row[column + base5][0];
            row[column][1] = row[column + base5][1];
        }
    }
}

constexpr std::array<Perm, 2UL * base5> make_adjoint_maps() {
    constexpr unsigned extent = 2UL * base5;
    std::array<Perm, 5> inverse{};
    for (unsigned digit = 0; digit < 5; ++digit) {
        for (unsigned port = 0; port < 6; ++port) {
            inverse[digit][digits.ports[digit][port]] = port;
        }
    }
    std::array<Perm, extent> maps{};
    maps[0] = digits.ports[0];
    for (unsigned size : {7U, 63U, 625U, extent}) {
        for (unsigned pos = size; pos > 0; --pos) {
            unsigned residue = pos - 1, digit = residue % 10;
            Perm prior = maps[residue / 10];
            for (unsigned source = 0; source < 6; ++source) {
                maps[residue][source] =
                    inverse[digit / 2][prior[digits.ports[digit % 5][source]]];
            }
        }
    }
    return maps;
}
inline constexpr auto adjoint_maps = make_adjoint_maps();
constexpr std::array<std::array<Byte, base5 + boundary - 1>, 6>
make_packed_adjoint() {
    const auto &maps = adjoint_maps;
    std::array<std::array<Byte, base5 + boundary - 1>, 6> out{};
    for (unsigned residue = 0; residue < base5; ++residue) {
        unsigned slot = ((boundary * residue) % base5) + boundary - 1;
        for (unsigned source = 0; source < 6; ++source) {
            out[source][slot] = static_cast<Byte>(
                maps[residue][source] | (maps[residue + base5][source] << 4U));
        }
    }
    for (auto &row : out) {
        for (unsigned column = 0; column < boundary - 1; ++column) {
            row[column] = row[column + base5];
        }
    }
    return out;
}
inline constexpr auto packed_adjoint_data = make_packed_adjoint();

constexpr std::array<Slice, 780> separator_indices() {
    constexpr unsigned offsets[] = {0, 0, 625, 750, 775},
                       steps[] = {1, 5, 25, 125, 625},
                       sizes[] = {10, 625, 125, 25, 5};
    std::array<Slice, 780> result{};
    for (unsigned column = 1, place = 10; column < 5; ++column, place *= 10) {
        for (unsigned block = 0; block < sizes[column]; ++block) {
            for (unsigned index = 0; index < boundary; ++index) {
                unsigned lift = boundary - 1 - index,
                         digit = (((steps[column] * block) + (base5 * lift)) /
                                  place) %
                                 10;
                result[offsets[column] + block].lane[index] =
                    static_cast<Byte>(6 * (digit % 5));
                result[offsets[column] + block].lane[index + boundary] =
                    static_cast<Byte>(6 * (digit / 2));
            }
        }
    }
    return result;
}
inline constexpr auto separator_index_data = separator_indices();

#ifdef __x86_64__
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
    for (unsigned port = 0; port < 6; ++port) {
        for (unsigned digit = 0; digit < 5; ++digit)
            alphabet.lane[6 * digit + port] =
                static_cast<Byte>(digits.ports[digit][port]);
    }
    for (unsigned lift = 0; lift < boundary; ++lift) {
        left.lane[2UL * lift] = left.lane[2 * lift + 1] =
            static_cast<Byte>(lift);
        right.lane[2UL * lift] = right.lane[2 * lift + 1] =
            static_cast<Byte>(lift + boundary);
    }
    for (unsigned column = 1, place = 10; column < 5; ++column, place *= 10)
        for (unsigned block = 0; block < sizes[column]; ++block) {
            auto &row = indices[offsets[column] + block];
            for (unsigned index = 0; index < boundary; ++index) {
                unsigned lift = boundary - 1 - index;
                unsigned digit =
                    ((steps[column] * block + base5 * lift) / place) % 10;
                row.lane[index] = static_cast<Byte>(6 * (digit % 5));
                row.lane[index + boundary] = static_cast<Byte>(6 * (digit / 2));
            }
        }
    const auto lut = _mm512_load_si512(&alphabet);
    const auto left_port = _mm512_load_si512(&left),
               right_port = _mm512_load_si512(&right);
    for (unsigned block = 0; block < base5 / 5; ++block) {
        __m512i idx[4];
        for (unsigned column = 1; column < 5; ++column)
            idx[column - 1] = _mm512_load_si512(
                &indices[offsets[column] + ((5UL * block) / steps[column])]);
        for (unsigned port = 0; port < 6; ++port) {
            auto value_lane = _mm512_set1_epi8(static_cast<char>(port));
            for (auto source : idx)
                value_lane = _mm512_permutexvar_epi8(
                    _mm512_add_epi8(value_lane, source), lut);
            _mm512_store_si512(&table.low[block].left[port],
                               _mm512_permutexvar_epi8(left_port, value_lane));
            _mm512_store_si512(&table.low[block].right[port],
                               _mm512_permutexvar_epi8(right_port, value_lane));
        }
    }
}

NC_CF_BYTE_PERMUTE inline U contract_separator_avx512(const CountTable &states,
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
        auto carry_value = static_cast<unsigned>(entry.first.carry[0]);
        unsigned lo = carry_value % base5, hi = carry_value / base5,
                 port = entry.first.point;
        const auto &map = table->low[lo / 5];
        const auto source = _mm512_load_si512(&map.left[port / 6]);
        // k runs from 31 down to zero with two lifts per coordinate.
        // Only the forward right point needs this first staggered digit.
        const auto even = digits.ports[(lo % 10) / 2][port % 6];
        const auto odd = digits.ports[((lo + 5) % 10) / 2][port % 6];
        const auto target =
            _mm512_mask_loadu_epi8(_mm512_load_si512(&map.right[even]),
                                   0x3333333333333333ULL, &map.right[odd]);
        auto image = _mm512_loadu_si512(&table->adjoint[0][hi]);
        for (unsigned index = 1; index < 6; ++index) {
            auto mask = _mm512_cmpeq_epi8_mask(
                source, _mm512_set1_epi8(static_cast<char>(index)));
            image =
                _mm512_mask_loadu_epi8(image, mask, &table->adjoint[index][hi]);
        }
        const U hits = std::popcount(_mm512_cmpneq_epi8_mask(image, target));
        add_count(result, hits * entry.second);
    }
    work.peak = std::max<U>(work.peak, 2UL * base5);
    work.separator_joins = states.size();
    work.stages += 9;
    return result;
}

// AVX2 builds the same 64-lane table in two 32-byte vectors. Four
// 16-byte lookup banks are selected with lane-local byte shuffles.
__attribute__((target("avx2,popcnt"))) inline __m256i
lookup64(__m256i idx, const Byte *table) {
    const auto mask = _mm256_set1_epi8(15);
    const auto low = _mm256_and_si256(idx, mask);
    const auto bank = _mm256_and_si256(idx, _mm256_set1_epi8(0x30));
    auto out = _mm256_setzero_si256();
    for (int lift = 0; lift < 2; ++lift) {
        auto lut = _mm256_broadcastsi128_si256(_mm_loadu_si128(
            reinterpret_cast<const __m128i *>(table + 16 * lift)));
        auto value = _mm256_shuffle_epi8(lut, low);
        auto selected = _mm256_cmpeq_epi8(
            bank, _mm256_set1_epi8(static_cast<char>(16 * lift)));
        out = _mm256_or_si256(out, _mm256_and_si256(value, selected));
    }
    return out;
}
__attribute__((target("avx2,popcnt"))) inline void
build_low_avx2(Separator &table, Work &work) {
    constexpr unsigned offsets[] = {0, 0, 625, 750, 775};
    constexpr unsigned steps[] = {1, 5, 25, 125, 625};
    // This source-independent atlas is compiled once. The charge covers its
    // full 49,920-byte footprint and each dynamic table lookup below.
    work.charge(128 + sizeof(separator_index_data) +
                (base5 / 5) * (8 + 6 * (1 + 2 * 4 * 4 + 4)));
    const auto &indices = separator_index_data;
    Slice alphabet{};
    for (unsigned port = 0; port < 6; ++port)
        for (unsigned digit = 0; digit < 5; ++digit)
            alphabet.lane[6 * digit + port] =
                static_cast<Byte>(digits.ports[digit][port]);
    for (unsigned block = 0; block < base5 / 5; ++block)
        for (unsigned port = 0; port < 6; ++port) {
            alignas(32) Byte values[64];
            for (unsigned half = 0; half < 2; ++half) {
                auto value_lane = _mm256_set1_epi8(static_cast<char>(port));
                for (unsigned column = 1; column < 5; ++column) {
                    const auto *idx = indices[offsets[column] +
                                              ((5UL * block) / steps[column])]
                                          .lane +
                                      32 * half;
                    value_lane = lookup64(
                        _mm256_add_epi8(
                            value_lane,
                            _mm256_loadu_si256(
                                reinterpret_cast<const __m256i *>(idx))),
                        alphabet.lane);
                }
                _mm256_store_si256(
                    reinterpret_cast<__m256i *>(values + 32 * half),
                    value_lane);
            }
            for (unsigned lift = 0; lift < boundary; ++lift) {
                table.low[block].left[port].lane[2UL * lift] =
                    table.low[block].left[port].lane[2 * lift + 1] =
                        values[lift];
                table.low[block].right[port].lane[2UL * lift] =
                    table.low[block].right[port].lane[2 * lift + 1] =
                        values[lift + boundary];
            }
        }
}
__attribute__((target("avx2,popcnt"))) inline unsigned
compare_lifts(const Byte *xv, const Byte *yv, unsigned hi) {
    auto source = _mm256_load_si256(reinterpret_cast<const __m256i *>(xv));
    auto target = _mm256_load_si256(reinterpret_cast<const __m256i *>(yv));
    auto image = _mm256_loadu_si256(
        reinterpret_cast<const __m256i *>(packed_adjoint_data[0].data() + hi));
    for (unsigned index = 1; index < 6; ++index) {
        auto candidate = _mm256_loadu_si256(reinterpret_cast<const __m256i *>(
            packed_adjoint_data[index].data() + hi));
        image = _mm256_blendv_epi8(
            image, candidate,
            _mm256_cmpeq_epi8(source,
                              _mm256_set1_epi8(static_cast<char>(index))));
    }
    auto nibble = _mm256_set1_epi8(15);
    auto low = _mm256_and_si256(image, nibble);
    auto high = _mm256_and_si256(_mm256_srli_epi16(image, 4), nibble);
    unsigned hits = 64 -
                    std::popcount(static_cast<unsigned>(
                        _mm256_movemask_epi8(_mm256_cmpeq_epi8(low, target)))) -
                    std::popcount(static_cast<unsigned>(
                        _mm256_movemask_epi8(_mm256_cmpeq_epi8(high, target))));
    return hits;
}
__attribute__((target("avx2,popcnt"))) inline U
contract_separator_avx2(const CountTable &states, Work &work) {
    auto table = std::make_unique_for_overwrite<Separator>();
    build_low_avx2(*table, work);
    // Pair the two adjoint lifts in nibbles. Each physical coordinate is
    // selected once, then the two exact comparisons are counted separately.
    work.charge(sizeof(packed_adjoint_data) + states.size() * 27);
    U result = 0;
    for (const auto &entry : states) {
        auto carry_value = static_cast<unsigned>(entry.first.carry[0]);
        unsigned lo = carry_value % base5, hi = carry_value / base5,
                 port = entry.first.point;
        const auto &map = table->low[lo / 5];
        auto even = digits.ports[(lo % 10) / 2][port % 6];
        auto odd = digits.ports[((lo + 5) % 10) / 2][port % 6];
        alignas(32) Byte xv[32], yv[32];
        for (unsigned lift = 0; lift < 32; ++lift) {
            xv[lift] = map.left[port / 6].lane[2UL * lift];
            yv[lift] = map.right[lift % 2 ? even : odd].lane[2UL * lift];
        }
        const unsigned hits = compare_lifts(xv, yv, hi);
        add_count(result, hits * entry.second);
    }
    work.peak = std::max<U>(work.peak, 2UL * base5);
    work.separator_joins = states.size();
    work.stages += 9;
    return result;
}
inline bool has_avx512_separator() {
    return __builtin_cpu_supports("avx512vbmi") &&
           __builtin_cpu_supports("avx512bw") &&
           __builtin_cpu_supports("popcnt");
}
inline bool has_avx2_separator() {
    return __builtin_cpu_supports("avx2") && __builtin_cpu_supports("popcnt");
}
inline bool separator_available() {
    return has_avx512_separator() || has_avx2_separator();
}

inline U contract_separator(const CountTable &states, Work &work) {
    return has_avx512_separator() ? contract_separator_avx512(states, work)
                                  : contract_separator_avx2(states, work);
}

inline bool use_separator(const CountTable &states, Work &work) {
    // The native reservation covers two dictionaries with at least 48
    // words per mode. Keep the temporary atlas in the unused second half.
    if (work.cap < 8192 || states.size() < 2048 || !separator_available())
        return false;
    static_assert(sizeof(Separator) + 2UL * base5 * sizeof(Perm) + 65536 <
                  8192UL * 48 * 8);
    work.charge(states.size());
    for (const auto &entry : states)
        if (entry.first.carry[0] >= U(base5) * base5)
            return false;
    return true;
}
#else
// AArch64 keeps four 16-byte lanes and uses the native four-table byte lookup.
inline void build_low_neon(Separator &table, Work &work) {
    constexpr unsigned offsets[] = {0, 0, 625, 750, 775},
                       steps[] = {1, 5, 25, 125, 625};
    work.charge(128 + sizeof(separator_index_data) +
                ((base5 / 5UL) * (8 + (6 * (1 + (4 * 4) + 4)))));
    const auto &indices = separator_index_data;
    Slice alphabet{};
    for (unsigned port = 0; port < 6; ++port) {
        for (unsigned digit = 0; digit < 5; ++digit) {
            alphabet.lane[(6 * digit) + port] =
                static_cast<Byte>(digits.ports[digit][port]);
        }
    }
    uint8x16x4_t lut{
        {
            vld1q_u8(alphabet.lane),
            vld1q_u8(alphabet.lane + 16),
            vld1q_u8(alphabet.lane + 32),
            vld1q_u8(alphabet.lane + 48),
        },
    };
    for (unsigned block = 0; block < base5 / 5; ++block) {
        for (unsigned port = 0; port < 6; ++port) {
            Byte values[64];
            for (std::size_t chunk = 0; chunk < 4; ++chunk) {
                auto value_lane = vdupq_n_u8(static_cast<Byte>(port));
                for (unsigned column = 1; column < 5; ++column) {
                    value_lane = vqtbl4q_u8(
                        lut,
                        vaddq_u8(
                            value_lane,
                            vld1q_u8(indices[offsets[column] +
                                             ((5UL * block) / steps[column])]
                                         .lane +
                                     (16 * chunk))));
                }
                vst1q_u8(values + (16 * chunk), value_lane);
            }
            for (unsigned lift = 0; lift < boundary; ++lift) {
                table.low[block].left[port].lane[2UL * lift] =
                    table.low[block].left[port].lane[(2UL * lift) + 1] =
                        values[lift];
                table.low[block].right[port].lane[2UL * lift] =
                    table.low[block].right[port].lane[(2UL * lift) + 1] =
                        values[lift + boundary];
            }
        }
    }
}
inline bool separator_available() { return true; }
inline bool use_separator(const CountTable &states, Work &work) {
    if (work.cap < 8192 || states.size() < 2048) {
        return false;
    }
    static_assert(sizeof(Separator) + (2UL * base5 * sizeof(Perm)) + 65536 <
                  8192UL * 48 * 8);
    work.charge(states.size());
    return std::ranges::all_of(states, [](const auto &entry) {
        return entry.first.carry[0] < U(base5) * base5;
    });
}
inline unsigned compare_lifts(const Byte *xv, const Byte *yv, unsigned hi) {
    unsigned hits = 0;
    for (std::size_t chunk = 0; chunk < 2; ++chunk) {
        auto source = vld1q_u8(xv + (16 * chunk)),
             target = vld1q_u8(yv + (16 * chunk));
        // Each lane selects its own column in one of six 16-byte rows.
        // TBL reads rows 0..3. TBX keeps those results for wrapped indices
        // and replaces only rows 4 and 5. Both lifts share this lookup.
        constexpr std::array<Byte, 16> lanes{
            0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
        };
        const auto offset = hi + (16 * chunk);
        const auto load = [offset](std::size_t row) {
            return vld1q_u8(packed_adjoint_data[row].data() + offset);
        };
        const uint8x16x4_t first{{load(0), load(1), load(2), load(3)}};
        const uint8x16x2_t last{{load(4), load(5)}};
        const auto indices =
            vaddq_u8(vshlq_n_u8(source, 4), vld1q_u8(lanes.data()));
        const auto image = vqtbx2q_u8(vqtbl4q_u8(first, indices), last,
                                      vsubq_u8(indices, vdupq_n_u8(64)));
        const auto low = vandq_u8(image, vdupq_n_u8(15));
        const auto high = vshrq_n_u8(image, 4);
        // Equality gives 255. Negate the two masks modulo 256 to
        // recover the match count (at most 32), including ties.
        const auto masks =
            vaddq_u8(vceqq_u8(low, target), vceqq_u8(high, target));
        const auto matches = static_cast<Byte>(0U - vaddvq_u8(masks));
        hits += 32U - matches;
    }
    return hits;
}
inline U contract_separator(const CountTable &states, Work &work) {
    auto table = std::make_unique_for_overwrite<Separator>();
    build_low_neon(*table, work);
    work.charge(sizeof(packed_adjoint_data) + (states.size() * 54));
    U result = 0;
    for (const auto &entry : states) {
        auto carry_value = static_cast<unsigned>(entry.first.carry[0]);
        unsigned lo = carry_value % base5, hi = carry_value / base5,
                 port = entry.first.point;
        const auto &map = table->low[lo / 5];
        auto even = digits.ports[(lo % 10) / 2][port % 6],
             odd = digits.ports[((lo + 5) % 10) / 2][port % 6];
        Byte xv[32], yv[32];
        for (unsigned lift = 0; lift < 32; ++lift) {
            xv[lift] = map.left[port / 6].lane[2UL * lift];
            yv[lift] =
                map.right[((lift % 2) != 0U) ? even : odd].lane[2UL * lift];
        }
        const unsigned hits = compare_lifts(xv, yv, hi);
        add_count(result, hits * entry.second);
    }
    work.peak = std::max<U>(work.peak, 2UL * base5);
    work.separator_joins = states.size();
    work.stages += 9;
    return result;
}
#endif

// Compile the two staggered images of digits 1..4 into the two nibbles.
// The alphabet depends only on the radix. Splitting it into constexpr
// pages bounds compiler evaluation and avoids a per-request low map.
using Page = std::array<std::array<std::array<Byte, 32>, 6>, 25>;
constexpr Page make_page(unsigned page) {
    Page out{};
    for (unsigned index = 0; index < 25; ++index) {
        for (unsigned lift = 0; lift < 32; ++lift) {
            unsigned residue =
                ((5 * ((25 * page) + index)) + (base5 * (31 - lift))) / 10;
            for (unsigned port = 0; port < 6; ++port) {
                unsigned left_port = port, right_port = port,
                         value_lane = residue;
                for (unsigned column = 0; column < 4;
                     ++column, value_lane /= 10) {
                    left_port = digits.ports[value_lane % 5][left_port];
                    right_port =
                        digits.ports[(value_lane % 10) / 2][right_port];
                }
                out[index][port][lift] =
                    static_cast<Byte>(left_port | (right_port << 4U));
            }
        }
    }
    return out;
}
template <unsigned I> inline constexpr auto page_data = make_page(I);
template <unsigned... I>
constexpr auto page_index(std::integer_sequence<unsigned, I...> /*unused*/) {
    return std::array<const Page *, sizeof...(I)>{&page_data<I>...};
}
inline constexpr auto pages =
    page_index(std::make_integer_sequence<unsigned, 25>{});
inline bool stream_available() {
#ifdef __x86_64__
    return has_avx2_separator();
#else
    return true;
#endif
}
inline unsigned stream_join(unsigned carry_value, unsigned port) {
    unsigned lo = carry_value % base5, block = lo / 5;
    const auto &row = (*pages[block / 25])[block % 25];
    unsigned even = digits.ports[(lo % 10) / 2][port % 6];
    unsigned odd = digits.ports[((lo + 5) % 10) / 2][port % 6];
    alignas(32) Byte source[32], target[32];
    for (unsigned lift = 0; lift < 32; ++lift) {
        source[lift] = row[port / 6][lift] & 15U;
        target[lift] = row[((lift % 2) != 0U) ? even : odd][lift] >> 4U;
    }
    return compare_lifts(source, target, carry_value / base5);
}
// For a unit multiplier and c<P, floor((c+xP)/10)<P/5.
// Thus the last nine columns always land inside the separator.
// Pending siblings occupy one frame per bit, independent of face mass.
inline U stream_count(const CountTable &states, unsigned depth,
                      unsigned columns, U free, U fixed, bool shared, bool any,
                      const Key &powers, const Key &multipliers, Work &work) {
    if (!stream_available() || states.size() != 1 || !shared || any ||
        depth < 19 || depth > 23 || columns != depth || (fixed != 0U) ||
        free != (U(1) << (depth - 3)) - 1 || multipliers[0] != 1 ||
        states.begin()->first.carry[0] >= powers[0] || work.cap < depth) {
        throw std::invalid_argument("invalid streamed carry chart");
    }
    const auto &root = *states.begin();
    struct Frame {
        U carry_value, power;
        unsigned point, left;
    };
    std::array<Frame, 16> stack{};
    static_assert(sizeof(stack) + 128 < 1024);
    work.charge((sizeof(Page) * pages.size()) + sizeof(pages) +
                sizeof(packed_adjoint_data));
    stack[0] = {
        U(root.first.carry[0]),
        U(powers[0]),
        root.first.point,
        depth - 9,
    };
    unsigned live = 1;
    U count = 0;
    while (live != 0U) {
        work.peak = std::max<U>(work.peak, live);
        auto node = stack[--live];
        if (node.left == 0U) {
#ifdef __x86_64__
            work.charge(31);
#else
            // Four units for the streamed row, then two groups of
            // 19 vector operations (2 inputs, 6 rows, 5 lookup,
            // 2 nibble operations, 2 compares, sum and reduction).
            work.charge(42);
#endif
            count += stream_join(unsigned(node.carry_value), node.point);
            ++work.separator_joins;
            continue;
        }
        work.charge(10);
        for (unsigned bit = 0; bit < 2; ++bit) {
            U residue = node.carry_value + (bit * node.power);
            unsigned port =
                (6 * digits.ports[residue / 10 % 5][node.point / 6]) +
                digits.ports[residue % 10 / 2][node.point % 6];
            stack[live++] = {residue / 10, node.power / 5, port, node.left - 1};
        }
    }
    work.stages = depth;
    return count * root.second;
}
} // namespace number_compiler::cf_lucas
#undef NC_CF_BYTE_PERMUTE
#endif
#endif
