#ifndef NUMBER_COMPILER_REV10_C0_SUFFIX_RESIDUAL_HPP
#define NUMBER_COMPILER_REV10_C0_SUFFIX_RESIDUAL_HPP

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <string_view>

namespace reflected_multiply {
constexpr unsigned kSuffixPlaneCount = 5U;
constexpr unsigned kSuffixMaxDigit = 9U;
struct C0SuffixResidual {
    std::string current;
    std::string previous;
    std::uint64_t transfers = 0;
    std::uint64_t cells = 0;
    bool refused = false;
    unsigned current_units = 0;
    unsigned previous_units = 0;
};

// One pair of directed sweeps, fused through their shared boundary. Digits
// are units-first bytes, with a zero outside the issued inlet. The two calls
// are not interchangeable because quiet chooses the physical alignment.
inline void c0_suffix_pair(std::string_view input, bool quiet,
                           std::size_t width, std::string &output) {
    constexpr std::array<unsigned char, 10> doubled{
        0, 2, 4, 6, 8, 0, 2, 4, 6, 8,
    };
    const auto first = [&](std::size_t index) -> unsigned {
        unsigned value = 0;
        if (index >= 2 && index - 2 < input.size()) {
            value = doubled[static_cast<unsigned char>(input[index - 2])];
        }
        if (index >= 1 && index - 1 < input.size()) {
            value += static_cast<unsigned char>(input[index - 1]) >=
                             kSuffixPlaneCount
                         ? 1U
                         : 0U;
        }
        return value;
    };
    const std::size_t shift = quiet ? 1U : 0U;
    unsigned carry = first(shift);
    output.resize(width);
    for (std::size_t position = 0; position < width; ++position) {
        const unsigned digit = first(position + shift + 1);
        output[position] = static_cast<char>(
            doubled[digit] + (carry >= kSuffixPlaneCount ? 1U : 0U));
        carry = digit;
    }
}

// Evaluate just the representative already admitted by the all-exterior
// miter. The caller authenticates its receipt and reserves these temporary
// buffers. Count cells in the same units as the Python representative.
struct C0ResidualInput {
    std::string_view inlet;
    std::size_t demand;
    std::size_t period;
    bool quiet;
    std::size_t offset;
    std::uint64_t max_cells;
    std::size_t current_start;
    std::size_t current_count;
    std::size_t previous_start;
    std::size_t previous_count;
};
struct C0CaptureInput {
    C0SuffixResidual &result;
    const std::string &current;
    const C0ResidualInput &input;
    std::size_t previous_offset;
    std::size_t position;
};
inline void c0_capture(C0CaptureInput args) {
    const auto &[result, current, input, previous_offset, position] = args;
    const auto &[inlet, demand, period, quiet, offset, max_cells, current_start,
                 current_count, previous_start, previous_count] = input;
    if (position == offset) {
        result.current_units = static_cast<unsigned char>(current[0]);
        result.current.assign(current, current_start, current_count);
    }
    if (position == previous_offset) {
        result.previous_units = static_cast<unsigned char>(current[0]);
        if (previous_count != 0) {
            result.previous.assign(current, previous_start, previous_count);
        }
    }
}
inline C0SuffixResidual c0_suffix_residual(C0ResidualInput input) {
    const auto &[inlet, demand, period, quiet, offset, max_cells, current_start,
                 current_count, previous_start, previous_count] = input;
    const bool admitted_shape =
        (inlet.size() == 425 && demand == 417 && period == 576) ||
        (inlet.size() == 434 && demand == 416 && period == 1728);
    if (!admitted_shape || offset >= period || (offset % 2) != 0 ||
        current_start > demand || current_count > demand - current_start ||
        previous_start > demand || previous_count > demand - previous_start ||
        inlet.front() == 0 ||
        ((static_cast<unsigned char>(inlet.front()) < kSuffixPlaneCount) !=
         quiet) ||
        std::any_of(inlet.begin(), inlet.end(), [](char digit) {
            return static_cast<unsigned char>(digit) > kSuffixMaxDigit;
        })) {
        throw std::invalid_argument("invalid C0 suffix residual geometry");
    }
    const std::size_t previous_offset = (offset + period - 2) % period;
    const std::size_t stop =
        previous_count == 0 ? offset : std::max(offset, previous_offset);
    const std::size_t pairs = stop / 2;
    const std::uint64_t extra = quiet ? 0U : 1U;
    const std::uint64_t pair_work =
        (2U * static_cast<std::uint64_t>(inlet.size())) + extra;
    const auto required = static_cast<std::uint64_t>(pairs) * pair_work;
    C0SuffixResidual result;
    if (required > max_cells) {
        result.refused = true;
        return result;
    }

    std::string current(inlet);
    std::string next;
    next.reserve(inlet.size() + 1);
    c0_capture({result, current, input, previous_offset, 0});
    for (std::size_t pair = 0; pair < pairs; ++pair) {
        const bool phase = (pair % 2) == 0 ? quiet : !quiet;
        const std::size_t width =
            (pair % 2) == 0 ? inlet.size() + (quiet ? 0U : 1U) : inlet.size();
        result.cells += current.size() + width;
        ++result.transfers;
        c0_suffix_pair(current, phase, width, next);
        if (next[0] == 0 || (static_cast<unsigned char>(next[0]) <
                             kSuffixPlaneCount) == phase) {
            result.current.clear();
            result.previous.clear();
            result.current_units = result.previous_units = 0;
            result.refused = true;
            return result;
        }
        current.swap(next);
        c0_capture({result, current, input, previous_offset, 2 * (pair + 1)});
    }
    return result;
}
} // namespace reflected_multiply
#endif
