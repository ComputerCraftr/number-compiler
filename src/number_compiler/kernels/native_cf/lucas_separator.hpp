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
#include <bit>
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
// Distinct dimensions and charges of the bounded separator, kept explicit so
// the vector chart and the source-owned work budget use the same geometry.
constexpr unsigned long digit_alphabet_size_wide = digit_alphabet_size;
constexpr unsigned slice_lanes = 64U;
constexpr unsigned page_size = 25U;
constexpr unsigned nibble_mask = 15U;
constexpr unsigned index_count = 780U;
constexpr unsigned low_block_count = base5 / digit_alphabet_size;
constexpr unsigned adjoint_short_extent = 7U;
constexpr unsigned adjoint_middle_extent = 63U;
constexpr unsigned adjoint_map_work = 19U;
constexpr unsigned adjoint_residue_work = 14U;
constexpr unsigned neon_table_setup_work = 128U;
constexpr unsigned neon_join_work = 54U;
constexpr unsigned separator_min_capacity = 8192U;
constexpr unsigned long separator_min_capacity_wide = separator_min_capacity;
constexpr unsigned separator_min_states = 2048U;
constexpr unsigned separator_atlas_overhead = 65536U;
constexpr unsigned dictionary_words_per_mode = 48U;
constexpr unsigned bytes_per_word = 8U;
constexpr unsigned low_block_setup_work = 8U;
constexpr unsigned stream_expansion_work = 10U;
constexpr unsigned closing_columns = 9U;
constexpr unsigned stream_min_depth = 19U;
constexpr unsigned stream_max_depth = 23U;
constexpr unsigned stream_stack_capacity = 16U;
constexpr unsigned stream_stack_slack = 128U;
constexpr unsigned stream_stack_bound = 1024U;
constexpr unsigned neon_terminal_work = 42U;
struct alignas(slice_lanes) Slice {
    Byte lane[slice_lanes];
};
struct LowMap {
    Slice left[port_count];
    Slice right[port_count];
};
struct Separator {
    // Two adjoint coefficients for each residue. A duplicate 31-residue
    // collar allows a wrap without taking any modular steps in the join.
    Byte adjoint[port_count][base5 + boundary - 1][2];
    LowMap low[base5 / digit_alphabet_size];
};

// Read the two outputs with a one-digit stagger. The left point already
// includes the lowest digit mod 5, the right still needs floor(digit/2).
// At the far side only the left point consumes the top digit.
// E(x)=y iff the two continuations agree. For a new low digit d,
// E_new = pi[floor(d/2)]^-1 E pi[d mod 5].
inline void build_adjoint(Separator &table, Work &work) {
    constexpr unsigned extent = 2UL * base5;
    work.charge((port_count * digit_alphabet_size) + port_count +
                ((adjoint_short_extent + adjoint_middle_extent +
                  low_block_count + extent) *
                 adjoint_map_work) +
                (base5 * adjoint_residue_work) + (port_count * (boundary - 1)));
    std::array<Perm, digit_alphabet_size> inverse{};
    for (unsigned digit = 0; digit < digit_alphabet_size; ++digit) {
        for (unsigned port = 0; port < port_count; ++port) {
            inverse[digit][digits.ports[digit][port]] = port;
        }
    }
    auto maps = std::make_unique_for_overwrite<Perm[]>(extent);
    maps[0] = digits.ports[0]; // 0..6249 with a leading zero in five places
    for (unsigned size : {7U, 63U, 625U, extent}) {
        for (unsigned pos = size; pos > 0; --pos) {
            unsigned residue = pos - 1;
            unsigned digit = residue % decimal_radix;
            Perm prior = maps[residue / decimal_radix];
            for (unsigned source = 0; source < port_count; ++source) {
                maps[residue][source] = inverse
                    [digit / 2]
                    [prior[digits.ports[digit % digit_alphabet_size][source]]];
            }
        }
    }
    // z = (H-k)/32 (mod 3125). Index by H-k to make the
    // backward coefficient a sliding window on the same cyclic atlas.
    for (unsigned residue = 0; residue < base5; ++residue) {
        unsigned slot = ((boundary * residue) % base5) + boundary - 1;
        for (unsigned source = 0; source < port_count; ++source) {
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
    std::array<Perm, digit_alphabet_size> inverse{};
    for (unsigned digit = 0; digit < digit_alphabet_size; ++digit) {
        for (unsigned port = 0; port < port_count; ++port) {
            inverse[digit][digits.ports[digit][port]] = port;
        }
    }
    std::array<Perm, extent> maps{};
    maps[0] = digits.ports[0];
    for (unsigned size : {7U, 63U, 625U, extent}) {
        for (unsigned pos = size; pos > 0; --pos) {
            unsigned residue = pos - 1;
            unsigned digit = residue % decimal_radix;
            Perm prior = maps[residue / decimal_radix];
            for (unsigned source = 0; source < port_count; ++source) {
                maps[residue][source] = inverse
                    [digit / 2]
                    [prior[digits.ports[digit % digit_alphabet_size][source]]];
            }
        }
    }
    return maps;
}
inline constexpr auto adjoint_maps = make_adjoint_maps();
constexpr std::array<std::array<Byte, base5 + boundary - 1>, port_count>
make_packed_adjoint() {
    const auto &maps = adjoint_maps;
    std::array<std::array<Byte, base5 + boundary - 1>, port_count> out{};
    for (unsigned residue = 0; residue < base5; ++residue) {
        unsigned slot = ((boundary * residue) % base5) + boundary - 1;
        for (unsigned source = 0; source < port_count; ++source) {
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

constexpr std::array<Slice, index_count> separator_indices() {
    constexpr unsigned offsets[] = {0, 0, 625, 750, 775};
    constexpr unsigned steps[] = {1, 5, 25, 125, 625};
    constexpr unsigned sizes[] = {10, 625, 125, 25, 5};
    std::array<Slice, index_count> result{};
    unsigned place = decimal_radix;
    for (unsigned column = 1; column < digit_alphabet_size;
         ++column, place *= decimal_radix) {
        for (unsigned block = 0; block < sizes[column]; ++block) {
            for (unsigned index = 0; index < boundary; ++index) {
                unsigned lift = boundary - 1 - index;
                unsigned digit =
                    (((steps[column] * block) + (base5 * lift)) / place) %
                    decimal_radix;
                result[offsets[column] + block].lane[index] = static_cast<Byte>(
                    port_count * (digit % digit_alphabet_size));
                result[offsets[column] + block].lane[index + boundary] =
                    static_cast<Byte>(port_count * (digit / 2));
            }
        }
    }
    return result;
}
inline constexpr auto separator_index_data = separator_indices();

#ifdef __x86_64__
constexpr unsigned x86_table_setup_work = 128U;
constexpr unsigned x86_join_work = 27U;
constexpr unsigned x86_terminal_work = 31U;
constexpr unsigned lookup_bank_bytes = 16U;
using ByteLanes512 = Byte __attribute__((vector_size(slice_lanes)));
using ByteLanes256 = Byte __attribute__((vector_size(boundary)));
// In L+3125*k, digit j changes only when L crosses a multiple of
// gcd(3125,10^j)=5^j. Its complete digit factor needs 32 columns, shared
// across all incoming points. Keep the period-ten units factor at the join.
NC_CF_BYTE_PERMUTE inline void build_low(Separator &table, Work &work) {
    constexpr unsigned offsets[] = {0, 0, 625, 750, 775};
    constexpr unsigned steps[] = {1, 5, 25, 125, 625};
    constexpr unsigned sizes[] = {10, 625, 125, 25, 5};
    constexpr unsigned count = index_count;
    // Each digit lane costs a quotient/residue, two port indices and a
    // write pair. Each SIMD lookup step is one add and one byte permutation.
    work.charge(x86_table_setup_work +
                (count * boundary * digit_alphabet_size) +
                ((base5 / digit_alphabet_size) *
                 (low_block_setup_work + (port_count * (1 + (2 * 4) + 4)))));
    Slice indices[count];
    Slice alphabet{};
    Slice left{};
    Slice right{};
    for (unsigned port = 0; port < port_count; ++port) {
        for (unsigned digit = 0; digit < digit_alphabet_size; ++digit) {
            alphabet.lane[(port_count * digit) + port] =
                static_cast<Byte>(digits.ports[digit][port]);
        }
    }
    for (unsigned lift = 0; lift < boundary; ++lift) {
        left.lane[2UL * lift] = left.lane[(2 * lift) + 1] =
            static_cast<Byte>(lift);
        right.lane[2UL * lift] = right.lane[(2 * lift) + 1] =
            static_cast<Byte>(lift + boundary);
    }
    for (unsigned column = 1, place = decimal_radix;
         column < digit_alphabet_size; ++column, place *= decimal_radix) {
        for (unsigned block = 0; block < sizes[column]; ++block) {
            auto &row = indices[offsets[column] + block];
            for (unsigned index = 0; index < boundary; ++index) {
                unsigned lift = boundary - 1 - index;
                unsigned digit =
                    (((steps[column] * block) + (base5 * lift)) / place) %
                    decimal_radix;
                row.lane[index] = static_cast<Byte>(
                    port_count * (digit % digit_alphabet_size));
                row.lane[index + boundary] =
                    static_cast<Byte>(port_count * (digit / 2));
            }
        }
    }
    const auto lut = _mm512_load_si512(&alphabet);
    const auto left_port = _mm512_load_si512(&left);
    const auto right_port = _mm512_load_si512(&right);
    for (unsigned block = 0; block < base5 / digit_alphabet_size; ++block) {
        __m512i idx[4];
        for (unsigned column = 1; column < digit_alphabet_size; ++column) {
            idx[column - 1] = _mm512_load_si512(
                &indices[offsets[column] +
                         ((digit_alphabet_size_wide * block) / steps[column])]);
        }
        for (unsigned port = 0; port < port_count; ++port) {
            auto value_lane = _mm512_set1_epi8(static_cast<char>(port));
            for (auto source : idx) {
                const auto sum = __builtin_bit_cast(
                    __m512i, __builtin_bit_cast(ByteLanes512, value_lane) +
                                 __builtin_bit_cast(ByteLanes512, source));
                value_lane = _mm512_permutexvar_epi8(sum, lut);
            }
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
    work.charge(states.size() * x86_join_work);
    U result = 0;
    for (const auto &entry : states) {
        auto carry_value = static_cast<unsigned>(entry.first.carry[0]);
        unsigned lo = carry_value % base5;
        unsigned hi = carry_value / base5;
        unsigned port = entry.first.point;
        const auto &map = table->low[lo / digit_alphabet_size];
        const auto source = _mm512_load_si512(&map.left[port / port_count]);
        // k runs from 31 down to zero with two lifts per coordinate.
        // Only the forward right point needs this first staggered digit.
        const auto even =
            digits.ports[(lo % decimal_radix) / 2][port % port_count];
        const auto odd =
            digits.ports[((lo + digit_alphabet_size) % decimal_radix) / 2]
                        [port % port_count];
        const auto target =
            _mm512_mask_loadu_epi8(_mm512_load_si512(&map.right[even]),
                                   0x3333333333333333ULL, &map.right[odd]);
        auto image = _mm512_loadu_si512(&table->adjoint[0][hi]);
        for (unsigned index = 1; index < port_count; ++index) {
            auto mask = _mm512_cmpeq_epi8_mask(
                source, _mm512_set1_epi8(static_cast<char>(index)));
            image =
                _mm512_mask_loadu_epi8(image, mask, &table->adjoint[index][hi]);
        }
        const U hits = static_cast<U>(
            std::popcount(_mm512_cmpneq_epi8_mask(image, target)));
        add_count(result, hits * entry.second);
    }
    work.peak = std::max<U>(work.peak, 2UL * base5);
    work.separator_joins = states.size();
    work.stages += closing_columns;
    return result;
}

// AVX2 builds the same 64-lane table in two 32-byte vectors. Four
// 16-byte lookup banks are selected with lane-local byte shuffles.
__attribute__((target("avx2,popcnt"))) inline __m256i
lookup64(__m256i idx, const Byte *table) {
    const auto mask = _mm256_set1_epi8(nibble_mask);
    const auto low = _mm256_and_si256(idx, mask);
    const auto bank = _mm256_and_si256(idx, _mm256_set1_epi8(0x30));
    auto out = _mm256_setzero_si256();
    for (unsigned lift = 0; lift < 2; ++lift) {
        auto lut = _mm256_broadcastsi128_si256(
            _mm_loadu_si128(reinterpret_cast<const __m128i *>(
                table + (std::size_t{lookup_bank_bytes} * lift))));
        auto value = _mm256_shuffle_epi8(lut, low);
        auto selected = _mm256_cmpeq_epi8(
            bank,
            _mm256_set1_epi8(static_cast<char>(lookup_bank_bytes * lift)));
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
    work.charge(
        x86_table_setup_work + sizeof(separator_index_data) +
        (static_cast<std::size_t>(low_block_count) *
         (low_block_setup_work + (port_count * (1 + (2 * 4 * 4) + 4)))));
    const auto &indices = separator_index_data;
    Slice alphabet{};
    for (unsigned port = 0; port < port_count; ++port) {
        for (unsigned digit = 0; digit < digit_alphabet_size; ++digit) {
            alphabet.lane[(port_count * digit) + port] =
                static_cast<Byte>(digits.ports[digit][port]);
        }
    }
    for (unsigned block = 0; block < base5 / digit_alphabet_size; ++block) {
        for (unsigned port = 0; port < port_count; ++port) {
            alignas(boundary) Byte values[slice_lanes];
            for (unsigned half = 0; half < 2; ++half) {
                auto value_lane = _mm256_set1_epi8(static_cast<char>(port));
                for (unsigned column = 1; column < digit_alphabet_size;
                     ++column) {
                    const auto *idx =
                        indices[offsets[column] +
                                ((digit_alphabet_size_wide * block) /
                                 steps[column])]
                            .lane +
                        (std::size_t{boundary} * half);
                    const auto source = _mm256_loadu_si256(
                        reinterpret_cast<const __m256i *>(idx));
                    const auto sum = __builtin_bit_cast(
                        __m256i, __builtin_bit_cast(ByteLanes256, value_lane) +
                                     __builtin_bit_cast(ByteLanes256, source));
                    value_lane = lookup64(sum, alphabet.lane);
                }
                _mm256_store_si256(reinterpret_cast<__m256i *>(
                                       values + (std::size_t{boundary} * half)),
                                   value_lane);
            }
            for (unsigned lift = 0; lift < boundary; ++lift) {
                table.low[block].left[port].lane[2UL * lift] =
                    table.low[block].left[port].lane[(2 * lift) + 1] =
                        values[lift];
                table.low[block].right[port].lane[2UL * lift] =
                    table.low[block].right[port].lane[(2 * lift) + 1] =
                        values[lift + boundary];
            }
        }
    }
}
__attribute__((target("avx2,popcnt"))) inline unsigned
compare_lifts(const Byte *xv, const Byte *yv, unsigned hi) {
    auto source = _mm256_load_si256(reinterpret_cast<const __m256i *>(xv));
    auto target = _mm256_load_si256(reinterpret_cast<const __m256i *>(yv));
    auto image = _mm256_loadu_si256(
        reinterpret_cast<const __m256i *>(packed_adjoint_data[0].data() + hi));
    for (unsigned index = 1; index < port_count; ++index) {
        auto candidate = _mm256_loadu_si256(reinterpret_cast<const __m256i *>(
            packed_adjoint_data[index].data() + hi));
        image = _mm256_blendv_epi8(
            image, candidate,
            _mm256_cmpeq_epi8(source,
                              _mm256_set1_epi8(static_cast<char>(index))));
    }
    auto nibble = _mm256_set1_epi8(nibble_mask);
    auto low = _mm256_and_si256(image, nibble);
    auto high = _mm256_and_si256(_mm256_srli_epi16(image, 4), nibble);
    unsigned hits =
        slice_lanes -
        static_cast<unsigned>(std::popcount(static_cast<unsigned>(
            _mm256_movemask_epi8(_mm256_cmpeq_epi8(low, target))))) -
        static_cast<unsigned>(std::popcount(static_cast<unsigned>(
            _mm256_movemask_epi8(_mm256_cmpeq_epi8(high, target)))));
    return hits;
}
__attribute__((target("avx2,popcnt"))) inline U
contract_separator_avx2(const CountTable &states, Work &work) {
    auto table = std::make_unique_for_overwrite<Separator>();
    build_low_avx2(*table, work);
    // Pair the two adjoint lifts in nibbles. Each physical coordinate is
    // selected once, then the two exact comparisons are counted separately.
    work.charge(sizeof(packed_adjoint_data) + (states.size() * x86_join_work));
    U result = 0;
    for (const auto &entry : states) {
        auto carry_value = static_cast<unsigned>(entry.first.carry[0]);
        unsigned lo = carry_value % base5;
        unsigned hi = carry_value / base5;
        unsigned port = entry.first.point;
        const auto &map = table->low[lo / digit_alphabet_size];
        auto even = digits.ports[(lo % decimal_radix) / 2][port % port_count];
        auto odd = digits.ports[((lo + digit_alphabet_size) % decimal_radix) /
                                2][port % port_count];
        alignas(boundary) Byte xv[boundary];
        alignas(boundary) Byte yv[boundary];
        for (unsigned lift = 0; lift < boundary; ++lift) {
            xv[lift] = map.left[port / port_count].lane[2UL * lift];
            yv[lift] =
                map.right[(lift % 2) != 0U ? even : odd].lane[2UL * lift];
        }
        const unsigned hits = compare_lifts(xv, yv, hi);
        add_count(result, hits * entry.second);
    }
    work.peak = std::max<U>(work.peak, 2UL * base5);
    work.separator_joins = states.size();
    work.stages += closing_columns;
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
    if (work.cap < separator_min_capacity ||
        states.size() < separator_min_states || !separator_available()) {
        return false;
    }
    static_assert(sizeof(Separator) + (2UL * base5 * sizeof(Perm)) +
                      separator_atlas_overhead <
                  separator_min_capacity_wide * dictionary_words_per_mode *
                      bytes_per_word);
    work.charge(states.size());
    return std::ranges::all_of(states, [](const auto &entry) {
        return entry.first.carry[0] < Wide(base5) * base5;
    });
}
#else
// AArch64 keeps four 16-byte lanes and uses the native four-table byte lookup.
inline void build_low_neon(Separator &table, Work &work) {
    constexpr unsigned offsets[] = {0, 0, 625, 750, 775};
    constexpr unsigned steps[] = {1, 5, 25, 125, 625};
    work.charge(neon_table_setup_work + sizeof(separator_index_data) +
                ((base5 / digit_alphabet_size_wide) *
                 (low_block_setup_work + (port_count * (1 + (4 * 4) + 4)))));
    const auto &indices = separator_index_data;
    Slice alphabet{};
    for (unsigned port = 0; port < port_count; ++port) {
        for (unsigned digit = 0; digit < digit_alphabet_size; ++digit) {
            alphabet.lane[(port_count * digit) + port] =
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
    for (unsigned block = 0; block < base5 / digit_alphabet_size; ++block) {
        for (unsigned port = 0; port < port_count; ++port) {
            Byte values[slice_lanes];
            for (std::size_t chunk = 0; chunk < 4; ++chunk) {
                auto value_lane = vdupq_n_u8(static_cast<Byte>(port));
                for (unsigned column = 1; column < digit_alphabet_size;
                     ++column) {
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
    if (work.cap < separator_min_capacity ||
        states.size() < separator_min_states) {
        return false;
    }
    static_assert(sizeof(Separator) + (2UL * base5 * sizeof(Perm)) +
                      separator_atlas_overhead <
                  separator_min_capacity_wide * dictionary_words_per_mode *
                      bytes_per_word);
    work.charge(states.size());
    return std::ranges::all_of(states, [](const auto &entry) {
        return entry.first.carry[0] < U(base5) * base5;
    });
}
inline unsigned compare_lifts(const Byte *xv, const Byte *yv, unsigned hi) {
    unsigned hits = 0;
    for (std::size_t chunk = 0; chunk < 2; ++chunk) {
        auto source = vld1q_u8(xv + (16 * chunk));
        auto target = vld1q_u8(yv + (16 * chunk));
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
        hits += boundary - matches;
    }
    return hits;
}
inline U contract_separator(const CountTable &states, Work &work) {
    auto table = std::make_unique_for_overwrite<Separator>();
    build_low_neon(*table, work);
    work.charge(sizeof(packed_adjoint_data) + (states.size() * neon_join_work));
    U result = 0;
    for (const auto &entry : states) {
        auto carry_value = static_cast<unsigned>(entry.first.carry[0]);
        unsigned lo = carry_value % base5;
        unsigned hi = carry_value / base5;
        unsigned port = entry.first.point;
        const auto &map = table->low[lo / digit_alphabet_size];
        auto even = digits.ports[(lo % decimal_radix) / 2][port % port_count];
        auto odd = digits.ports[((lo + digit_alphabet_size) % decimal_radix) /
                                2][port % port_count];
        Byte xv[boundary];
        Byte yv[boundary];
        for (unsigned lift = 0; lift < boundary; ++lift) {
            xv[lift] = map.left[port / port_count].lane[2UL * lift];
            yv[lift] =
                map.right[((lift % 2) != 0U) ? even : odd].lane[2UL * lift];
        }
        const unsigned hits = compare_lifts(xv, yv, hi);
        add_count(result, hits * entry.second);
    }
    work.peak = std::max<U>(work.peak, 2UL * base5);
    work.separator_joins = states.size();
    work.stages += closing_columns;
    return result;
}
#endif

// Compile the two staggered images of digits 1..4 into the two nibbles.
// The alphabet depends only on the radix. Splitting it into constexpr
// pages bounds compiler evaluation and avoids a per-request low map.
using Page =
    std::array<std::array<std::array<Byte, boundary>, port_count>, page_size>;
constexpr Page make_page(unsigned page) {
    Page out{};
    for (unsigned index = 0; index < page_size; ++index) {
        for (unsigned lift = 0; lift < boundary; ++lift) {
            unsigned residue =
                ((digit_alphabet_size * ((page_size * page) + index)) +
                 (base5 * ((boundary - 1U) - lift))) /
                decimal_radix;
            for (unsigned port = 0; port < port_count; ++port) {
                unsigned left_port = port;
                unsigned right_port = port;
                unsigned value_lane = residue;
                for (unsigned column = 0; column < 4;
                     ++column, value_lane /= decimal_radix) {
                    left_port =
                        digits
                            .ports[value_lane % digit_alphabet_size][left_port];
                    right_port = digits.ports[(value_lane % decimal_radix) / 2]
                                             [right_port];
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
struct StreamJoinInput {
    unsigned carry_value;
    unsigned port;
};

inline unsigned stream_join(const StreamJoinInput &input) {
    const auto carry_value = input.carry_value;
    const auto port = input.port;
    unsigned lo = carry_value % base5;
    unsigned block = lo / digit_alphabet_size;
    const auto &row = (*pages[block / page_size])[block % page_size];
    unsigned even = digits.ports[(lo % decimal_radix) / 2][port % port_count];
    unsigned odd = digits.ports[((lo + digit_alphabet_size) % decimal_radix) /
                                2][port % port_count];
    alignas(boundary) Byte source[boundary];
    alignas(boundary) Byte target[boundary];
    for (unsigned lift = 0; lift < boundary; ++lift) {
        source[lift] = row[port / port_count][lift] & nibble_mask;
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
        depth < stream_min_depth || depth > stream_max_depth ||
        columns != depth || (fixed != 0U) ||
        free != (U(1) << (depth - 3)) - 1 || multipliers[0] != 1 ||
        states.begin()->first.carry[0] >= powers[0] || work.cap < depth) {
        throw std::invalid_argument("invalid streamed carry chart");
    }
    const auto &root = *states.begin();
    struct Frame {
        U carry_value, power;
        unsigned point, left;
    };
    std::array<Frame, stream_stack_capacity> stack{};
    static_assert(sizeof(stack) + stream_stack_slack < stream_stack_bound);
    work.charge((sizeof(Page) * pages.size()) + sizeof(pages) +
                sizeof(packed_adjoint_data));
    stack[0] = {
        U(root.first.carry[0]),
        U(powers[0]),
        root.first.point,
        depth - closing_columns,
    };
    unsigned live = 1;
    U count = 0;
    while (live != 0U) {
        work.peak = std::max<U>(work.peak, live);
        auto node = stack[--live];
        if (node.left == 0U) {
#ifdef __x86_64__
            work.charge(x86_terminal_work);
#else
            // Four units for the streamed row, then two groups of
            // 19 vector operations (2 inputs, 6 rows, 5 lookup,
            // 2 nibble operations, 2 compares, sum and reduction).
            work.charge(neon_terminal_work);
#endif
            count += stream_join({unsigned(node.carry_value), node.point});
            ++work.separator_joins;
            continue;
        }
        work.charge(stream_expansion_work);
        for (unsigned bit = 0; bit < 2; ++bit) {
            U residue = node.carry_value + (bit * node.power);
            unsigned port =
                (port_count *
                 digits.ports[residue / decimal_radix % digit_alphabet_size]
                             [node.point / port_count]) +
                digits.ports[residue % decimal_radix / 2]
                            [node.point % port_count];
            stack[live++] = {
                residue / decimal_radix,
                node.power / digit_alphabet_size,
                port,
                node.left - 1,
            };
        }
    }
    work.stages = depth;
    return count * root.second;
}
} // namespace number_compiler::cf_lucas
#undef NC_CF_BYTE_PERMUTE
#endif
#endif
