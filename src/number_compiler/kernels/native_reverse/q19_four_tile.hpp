#ifndef NUMBER_COMPILER_NATIVE_Q19_FOUR_TILE_HPP
#define NUMBER_COMPILER_NATIVE_Q19_FOUR_TILE_HPP

#include "../native_common/bitplane_word.hpp"
#include "guarded_q19_clock.hpp"
#include "q19_border_leaves.hpp"

#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <span>
#include <vector>

namespace causal_add::q19_tile {
constexpr unsigned kFourWordBitsU = 64U;
constexpr int kFourPlaneCount = 5;
constexpr unsigned kFourHalfWordBits = 32U;
constexpr unsigned kFourDecimalBaseU = 10U;
constexpr unsigned kFourClockShift = 36U;
constexpr unsigned kFourPropagateU = 9U;
constexpr unsigned kFourMaxSumU = 19U;
constexpr int kFourDecimalBase = 10;
constexpr unsigned kFourByteMask = 255U;
constexpr int kFourWordBits = 64;
constexpr unsigned kFourLaneShift17 = 17U;
constexpr unsigned kFourLaneShift14 = 14U;
constexpr int kFourBitSlice = 8;
constexpr unsigned kFourWordLastBitU = 63U;

using Word = std::uint64_t;
using Planes = std::array<Word, kFourPlaneCount>;

using bitplane_word::ones;
using bitplane_word::reverse_bits;

struct Field {
    std::size_t width = 0;
    std::vector<Planes> words;

    explicit Field(std::size_t physical_width)
        : width(physical_width),
          words(((((physical_width + 1U) / 2U) + kFourWordLastBitU) /
                 kFourWordBitsU)) {}

    void put(std::size_t index, unsigned value) {
        for (unsigned bit = 0; bit < kFourPlaneCount; ++bit) {
            words[index / kFourWordBitsU][bit] |= Word((value >> bit) & 1U)
                                                  << (index % kFourWordBitsU);
        }
    }

    // Publish a certified constant band in packed words. Partial words
    // join already emitted neighbouring cores without decoding any digits.
    void fill_uniform(std::size_t first, std::size_t last, unsigned value) {
        Planes full{};
        for (unsigned bit = 0; bit < kFourPlaneCount; ++bit) {
            full[bit] = Word(0) - Word((value >> bit) & 1U);
        }
        auto edge = [&](std::size_t lo, std::size_t hi) {
            const Word mask = ones(unsigned(hi - ((lo / 64U) * 64U))) &
                              ~ones(unsigned(lo % 64U));
            for (unsigned bit = 0; bit < kFourPlaneCount; ++bit) {
                words[lo / kFourWordBitsU][bit] |= full[bit] & mask;
            }
        };
        if (first % kFourWordBitsU != 0U) {
            const auto end = std::min(last, ((first / 64U) + 1) * 64U);
            edge(first, end);
            first = end;
        }
        if (first >= last) {
            return;
        }
        const auto end = last / 64U * 64U;
        using Offset = std::vector<Planes>::difference_type;
        std::fill(words.begin() + static_cast<Offset>(first / kFourWordBitsU),
                  words.begin() + static_cast<Offset>(end / kFourWordBitsU),
                  full);
        if (end < last) {
            edge(end, last);
        }
    }
    unsigned get(std::size_t index) const {
        unsigned result = 0;
        for (unsigned bit = 0; bit < kFourPlaneCount; ++bit) {
            result |= unsigned((words[index / kFourWordBitsU][bit] >>
                                (index % kFourWordBitsU)) &
                               1U)
                      << bit;
        }
        return result;
    }

    struct WindowInput {
        std::size_t start;
        unsigned bit;
    };
    Word window(WindowInput input) const {
        const auto &[start, bit] = input;
        const auto block = start / 64U;
        const auto shift = unsigned(start % 64U);
        Word result = words[block][bit] >> shift;
        if (shift != 0U && block + 1U < words.size()) {
            result |= words[block + 1U][bit] << (kFourWordBitsU - shift);
        }
        return result;
    }

    // Read the physical field in exterior-to-center order, reflecting only
    // where the requested 64-column window crosses the physical midpoint.
    Planes source(std::size_t start) const {
        Planes result{};
        const auto half = (width + 1U) / 2U;
        const auto left = unsigned(std::min<std::size_t>(64U, half - start));
        const auto right =
            unsigned(std::min<std::size_t>(64U - left, width - start - left));
        for (unsigned bit = 0; bit < kFourPlaneCount; ++bit) {
            if (left != 0U) {
                result[bit] = window({start, bit}) & ones(left);
            }
            if (right != 0U) {
                const auto mirrored = width - start - left - right;
                const Word back = window({mirrored, bit}) & ones(right);
                result[bit] |= (reverse_bits(back) >> (kFourWordBitsU - right))
                               << left;
            }
        }
        return result;
    }
};

struct Work {
    std::uint64_t attempts = 0, actions = 0, tiles = 0, refused = 0;
    std::uint64_t converted_pairs = 0, peak_bytes = 0, edge_clocks = 0;
    std::uint64_t macro_spans = 0, macro_cores = 0, macro_source_words = 0;
    std::uint64_t marker_spans = 0, marker_cores = 0;
};

inline Field pack(std::size_t width, std::span<const std::uint32_t> half,
                  int center, Work &work) {
    Field field(width);
    for (std::size_t index = 0; index < half.size(); ++index) {
        field.put(index, half[index]);
    }
    if (center >= 0) {
        field.put(half.size(), unsigned(2 * center));
    }
    work.converted_pairs += half.size();
    return field;
}

// The caller supplies an authenticated folded field at physical width >= 64.
template <typename Read> inline int issue_clock(Read read, Work &work) {
    std::array<std::uint32_t, kFourBitSlice> prefix{};
    prefix[0] = read(0U);
    if (prefix[0] >= kFourLaneShift14 && prefix[0] <= kFourLaneShift17) {
        // The first birth gives outer 5..8; the quiet step gives 10..17.
        // Its birth leaves outer 1..8. Tick zero is the low bit.
        ++work.edge_clocks;
        return kFourPlaneCount;
    }
    for (std::size_t index = 1; index < prefix.size(); ++index) {
        prefix[index] = read(index);
    }
    return guarded_clock::four(prefix);
}

// One stage over bitplanes. A valid output interval starts after the first
// exact carry reset and ends before the final reset, with a birth extending
// the latter by one. The outer boundary has a known zero carry inlet.
inline Planes advance(Planes source, bool birth, bool outer, int &lo, int &hi) {
    const Word equal = border::equal(source);
    const Word definite = (~equal) & ones(unsigned(hi)) & ~ones(unsigned(lo));
    if (definite == 0U) {
        hi = lo;
        return {};
    }
    const int first = std::countr_zero(definite);
    const int last = 63 - std::countl_zero(definite);
    lo = outer ? 0 : first + 1;
    hi = std::min(hi, last + int(birth));
    // Same marked Boolean carry kernel as the recursive border owner.
    // Inlets outside this protected interval may be arbitrary: the two
    // reset witnesses above make the retained interior independent of them.
    return border::leaf<false>(source, kFourWordBits, 0, 0, birth,
                               unsigned(outer));
}

// Exact action admission on a packed source cone. The first four columns
// at either end are protection, not a temporal countdown in a key. After
// four ticks every selected interior column has the same guarded response.
inline unsigned uniform_value(const Planes &source, Word required) {
    unsigned coefficient = 0;
    for (unsigned bit = 0; bit < kFourPlaneCount; ++bit) {
        const Word active = source[bit] & required;
        if (active == required) {
            coefficient |= 1U << bit;
        } else if (active != 0U) {
            return kFourByteMask;
        }
    }
    return coefficient;
}
// Use the same constant-marker algebra as the recursive source owner.
// Only the forced first birth can erase a mixed reset sheet. No EQ run is
// admitted here; unresolved directional EQ inlets stay on the exact leaf.
inline unsigned uniform_birth_marker(const Planes &source, Word required) {
    // The two reset representatives differ by nine, hence have opposite
    // parity. Every other bitplane must be constant, parity, or its inverse.
    // Reject ordinary dense fields before decoding a candidate coefficient.
    const Word parity = source[0] & required;
    const Word second = source[1] & required;
    if (parity == 0U || parity == required ||
        (second != 0U && second != required && second != parity &&
         second != (required ^ parity))) {
        return kFourByteMask;
    }
    const unsigned first = border::digit(
        source, static_cast<unsigned>(std::countr_zero(required)));
    const int marker = border::reset_marker(first);
    if (marker < 0 || (border::reset_marker_matches(source, unsigned(marker)) &
                       required) != required) {
        return kFourByteMask;
    }
    return unsigned(marker);
}
constexpr auto marker_four = [] {
    std::array<unsigned, 10> out{};
    for (unsigned marker = 0; marker < kFourDecimalBase; ++marker) {
        auto coefficient = 2U * marker;
        for (unsigned tick = 0; tick < 3; ++tick) {
            coefficient = border::uniform_mark(coefficient).successor;
        }
        out[marker] = coefficient;
    }
    return out;
}();

// The receiving source remains untouched until every tile has valid halos.
struct MacroInput {
    const Field &input;
    Field &output;
    Work &work;
    Planes &value;
    std::size_t &offset;
    unsigned count;
    int local;
    int clock;
    bool macro_enabled;
    bool marker_enabled;
    std::size_t half;
};
inline bool try_macro(MacroInput args) {
    const auto &[input, output, work, value, offset, count, local, clock,
                 macro_enabled, marker_enabled, half] = args;
    const auto input_half = (input.width + 1U) / 2U;
    if (!macro_enabled || offset < 4U || count != kFourHalfWordBits ||
        offset + kFourClockShift > input_half) {
        return false;
    }

    // The already loaded tile verifies a forty-column cone before
    // any four-stage execution. The current source value, not a
    // raw tile key, selects the uniform marked action.
    const Word required =
        ones(unsigned(local + 36)) & ~ones(unsigned(local - 4));
    const unsigned coefficient = uniform_value(value, required);
    // A raw uniform action wins first. For a mixed field only try
    // the normalized marker if the source clock authenticates birth.
    const unsigned marker =
        marker_enabled && (unsigned(clock) & 1U) != 0U && coefficient >= 19U
            ? uniform_birth_marker(value, required)
            : 255U;
    if ((coefficient < kFourMaxSumU && coefficient != kFourPropagateU) ||
        marker < kFourDecimalBaseU) {
        // Grow the admitted range using packed reset masks, not
        // individual 32-column tile dispatches. Only on this
        // successful guard do we inspect subsequent word blocks.
        auto end = offset + kFourClockShift;
        while (end < input_half) {
            const auto block = end / 64U;
            const auto origin = block * 64U;
            const auto stop = std::min(input_half, origin + 64U);
            const Word active =
                ones(unsigned(stop - origin)) & ~ones(unsigned(end - origin));
            const Word match =
                marker < 10U
                    ? border::reset_marker_matches(input.words[block], marker)
                    : border::coefficient_matches(input.words[block],
                                                  coefficient);
            const Word different = active & ~match;
            ++work.macro_source_words;
            if (different != 0U) {
                end = origin +
                      static_cast<std::size_t>(std::countr_zero(different));
                break;
            }
            end = stop;
        }
        const auto stop = std::min(half, end - 4U) / 32U * 32U;
        output.fill_uniform(offset, stop,
                            marker < kFourDecimalBaseU
                                ? marker_four[marker]
                                : border::uniform_four[coefficient]);
        ++work.macro_spans;
        const auto cores = (stop - offset) / 32U;
        work.macro_cores += cores;
        if (marker < kFourDecimalBaseU) {
            ++work.marker_spans;
            work.marker_cores += cores;
        }
        offset = stop - kFourHalfWordBits;
        return true;
    }

    return false;
}
inline bool four(const Field &input, Field &output, Work &work,
                 int issued_clock = -1, bool macro_enabled = true,
                 bool marker_enabled = true, int *completed_clock = nullptr) {
    ++work.attempts;
    if (input.width < kFourWordBitsU) {
        ++work.refused;
        return false;
    }
    int clock = issued_clock;
    if (clock < 0) {
        clock = issue_clock(
            [&input](std::size_t index) { return input.get(index); }, work);
    }
    if (clock < 0) {
        ++work.refused;
        return false;
    }
    const std::size_t width =
        input.width + std::size_t(std::popcount(unsigned(clock)));
    const auto half = (width + 1U) / 2U;
    output = Field(width);
    for (std::size_t offset = 0; offset < half; offset += kFourHalfWordBits) {
        const auto start = offset >= 16U ? offset - 16U : 0U;
        const int local = int(offset - start);
        const auto count = unsigned(std::min<std::size_t>(32U, half - offset));
        Planes value = input.source(start);
        if (try_macro({
                input,
                output,
                work,
                value,
                offset,
                count,
                local,
                clock,
                macro_enabled,
                marker_enabled,
                half,
            })) {
            continue;
        }

        int lo = 0;
        int hi =
            int(std::min<std::size_t>(kFourWordBitsU, input.width - start));
        for (unsigned tick = 0; tick < 4; ++tick) {
            value = advance(value, ((unsigned(clock) >> tick) & 1U) != 0U,
                            start == 0U, lo, hi);
            if (lo >= hi) {
                break;
            }
        }
        ++work.tiles;
        if (lo > local || hi < local + int(count)) {
            ++work.refused;
            return false;
        }
        for (unsigned bit = 0; bit < kFourPlaneCount; ++bit) {
            output.words[offset / kFourWordBitsU][bit] |=
                ((value[bit] >> unsigned(local)) & ones(count))
                << (offset % kFourWordBitsU);
        }
    }
    ++work.actions;
    if (completed_clock != nullptr) {
        *completed_clock = clock;
    }
    return true;
}

} // namespace causal_add::q19_tile
#endif
