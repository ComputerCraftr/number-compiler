#ifndef NUMBER_COMPILER_REV10_C0_POINTED_APERTURE_HPP
#define NUMBER_COMPILER_REV10_C0_POINTED_APERTURE_HPP

#include "relative_return.hpp"
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <string_view>
#include <vector>

namespace reflected_multiply {
constexpr int kPointedHalfRadix = 5;
constexpr int kPointedDecimalBase = 10;
constexpr unsigned kPointedMaxDigit = 9U;
constexpr unsigned kPointedKiB = 1024U;
constexpr int kPointedMiBCount = 8;
constexpr int kPointedPairLimit = 16384;
constexpr int kPointedWidthLimit = 4096;
constexpr int kPointedMinimumSource = 5;
constexpr int kPointedStencilCells = 1000;
struct C0PointedAperture {
    std::vector<char> cells;
    std::uint64_t literal = 0;
    std::uint64_t clipped = 0;
};

constexpr auto cut_stencil() {
    std::array<std::uint8_t, kPointedStencilCells> table{};
    for (int left = 0; left < kPointedDecimalBase; ++left) {
        for (int center = 0; center < kPointedDecimalBase; ++center) {
            for (int right = 0; right < kPointedDecimalBase; ++right) {
                const auto index = (100 * static_cast<std::size_t>(left)) +
                                   (10 * static_cast<std::size_t>(center)) +
                                   static_cast<std::size_t>(right);
                // The receiving aperture is ordered from the units end.
                const int physical_left = right;
                const int physical_right = left;
                table[index] = static_cast<std::uint8_t>(
                    relative_cell(2, kPointedHalfRadix, physical_left, center,
                                  physical_right));
            }
        }
    }
    return table;
}

// Exact literal prefix followed by LSD-first collared pairs. The two buffer
// lengths, literal cells and clipped pair cells are independently bounded.
struct PointedCarryInput {
    std::vector<std::uint8_t> &next;
    std::size_t width;
    int carry;
};
inline void c0_pointed_carry(PointedCarryInput input) {
    const auto &[next, width, carry] = input;
    if (carry != 0) {

        if (next.size() == width) {
            throw std::invalid_argument("C0 literal aperture width exceeded");
        }
        next.push_back(static_cast<std::uint8_t>(carry));
    }
}
inline C0PointedAperture
c0_pointed_aperture(std::string_view source, std::size_t offset,
                    std::size_t width, bool birth, std::size_t halo,
                    std::size_t pairs, std::size_t stop, std::uint64_t cap,
                    bool retain_source = false) {
    if (source.size() < kPointedMinimumSource || source.size() > width ||
        offset > kPointedWidthLimit || width > kPointedWidthLimit || stop < 4 ||
        stop > halo || halo > width || pairs > kPointedPairLimit ||
        cap > (std::uint64_t{kPointedMiBCount} * kPointedKiB * kPointedKiB) ||
        source.front() == 0 || source.back() == 0 ||
        std::any_of(source.begin(), source.end(), [](char digit) {
            return static_cast<unsigned char>(digit) > kPointedMaxDigit;
        })) {
        throw std::invalid_argument("invalid C0 aperture extent");
    }
    std::vector<std::uint8_t> row;
    std::vector<std::uint8_t> next;
    row.reserve(width);
    next.reserve(width);
    for (char digit : source) {
        row.push_back(static_cast<std::uint8_t>(digit));
    }
    C0PointedAperture result;
    for (std::size_t tick = 0; tick < offset; ++tick) {
        result.literal += row.size();
        if (result.literal > cap) {
            throw std::invalid_argument("C0 literal aperture work exceeded");
        }
        next.resize(row.size());
        int carry = 0;
        for (std::size_t index = 0; index < row.size(); ++index) {
            const int merged = (2 * row[row.size() - 1 - index]) + carry;
            next[index] =
                static_cast<std::uint8_t>(merged % kPointedDecimalBase);
            carry = merged / kPointedDecimalBase;
        }
        c0_pointed_carry({next, width, carry});
        row.swap(next);
    }
    if (row.size() != width || (row.front() >= kPointedHalfRadix) != birth) {
        throw std::invalid_argument("C0 aperture anchor mismatch");
    }
    row.resize(halo);
    static constexpr auto table = cut_stencil();
    for (std::size_t step = 0; step < pairs; ++step, birth = !birth) {
        const std::size_t size = row.size() - static_cast<std::size_t>(!birth);
        result.clipped += size;
        if (size < stop || result.literal + result.clipped > cap) {
            throw std::invalid_argument("C0 clipped aperture budget exceeded");
        }
        next.resize(size);
        if (birth) {
            next[0] = 2;
        }
        std::uint8_t left = 0;
        for (std::size_t index = 0; index + 1 < row.size(); ++index) {
            const auto middle = row[index];
            const auto key = static_cast<std::size_t>(
                (100 * left) + (10 * middle) + row[index + 1]);
            next[index + static_cast<std::size_t>(birth)] = table[key];
            left = middle;
        }
        row.swap(next);
    }
    if (row.size() != stop) {
        throw std::invalid_argument("C0 aperture did not end at its demand");
    }
    const auto begin = retain_source ? std::size_t{0} : row.size() - 4;
    result.cells.reserve(row.size() - begin);
    for (std::size_t index = begin; index < row.size(); ++index) {
        result.cells.push_back(static_cast<char>(row[index]));
    }
    return result;
}
} // namespace reflected_multiply
#endif
