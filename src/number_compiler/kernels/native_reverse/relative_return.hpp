#ifndef NUMBER_COMPILER_RELATIVE_RETURN_HPP
#define NUMBER_COMPILER_RELATIVE_RETURN_HPP

#include <cstddef>
#include <cstdint>
#include <string_view>

namespace reflected_multiply {
struct RelativeDemand {
    int multiplier;
    std::int64_t steps;
};
struct RelativeRadices {
    int multiplier;
    int base;
};
constexpr unsigned uniform_mask = 8U;
constexpr unsigned translation_mask = uniform_mask - 1U;
constexpr int probe_count = 8;
constexpr int minimum_steps = 64;
constexpr int span_scale = 8;
constexpr int span_margin = 64;
struct RelativeRun {
    std::int64_t lo = 0;
    std::int64_t hi = 0;
    int shift = 0;
    bool uniform = false;
};

constexpr int relative_cell(int multiplier, int base, int left, int digit,
                            int right) {
    const int left_intermediate = (multiplier * (digit % base)) + (left / base);
    const int right_intermediate =
        (multiplier * (right % base)) + (digit / base);
    return (multiplier * (left_intermediate % base)) +
           (right_intermediate / base);
}

inline unsigned relative_matches(std::string_view source, std::int64_t position,
                                 RelativeRadices radices) {
    const auto [multiplier, base] = radices;
    const int left = source[static_cast<std::size_t>(position - 2)] - '0';
    const int digit = source[static_cast<std::size_t>(position - 1)] - '0';
    const int right = source[static_cast<std::size_t>(position)] - '0';
    const int result = relative_cell(multiplier, base, left, digit, right);
    return (result == right ? 1U : 0U) | (result == digit ? 2U : 0U) |
           (result == left ? 4U : 0U) |
           (left == digit && digit == right ? uniform_mask : 0U);
}

// Check the exact two-tick nearest-neighbour action at every covered source
// triple. Bits 0..2 identify translations. Bit 3 certifies the six-gate
// uniform return. The digit triple supplies the physical carry inlet.
inline RelativeRun relative_run(std::string_view source,
                                RelativeDemand demand) {
    const auto [multiplier, steps] = demand;
    const auto size = static_cast<std::int64_t>(source.size());
    if (steps < minimum_steps || steps > (size - span_margin) / span_scale) {
        return {};
    }
    const auto threshold = (span_scale * steps) + span_margin;
    const int base = 10 / multiplier;
    // Every threshold-length interval contains a complete aligned half-span.
    // If each full half-span fails a few exact triples, no eligible interval
    // exists, so ordinary nonrepeating sources avoid a complete scan.
    const auto block = threshold / 2;
    bool possible = false;
    for (std::int64_t begin = 0; begin + block <= size && !possible;
         begin += block) {
        unsigned shifts = translation_mask | uniform_mask;
        for (int probe = 0; probe < probe_count && (shifts != 0); ++probe) {
            const auto position =
                begin + 2 + ((block - 3) * probe / (probe_count - 1));
            shifts &= relative_matches(source, position, {multiplier, base});
        }
        possible = shifts != 0;
    }
    if (!possible) {
        return {};
    }
    RelativeRun best;
    std::int64_t start[4] = {};
    for (std::int64_t position = 2; position < size; ++position) {
        const unsigned matches =
            relative_matches(source, position, {multiplier, base});
        for (unsigned shift = 0; shift < 4; ++shift) {
            if ((matches & (1U << shift)) == 0) {
                start[shift] = position - 1;
            } else if (position + 1 - start[shift] > best.hi - best.lo) {
                best = {
                    start[shift],
                    position + 1,
                    shift == 3U ? 0 : static_cast<int>(shift),
                    shift == 3U,
                };
            }
        }
    }
    return best.hi - best.lo < threshold ? RelativeRun{} : best;
}
} // namespace reflected_multiply
#endif
