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
struct C0PointedAperture {
    std::vector<char> cells;
    std::uint64_t literal = 0;
    std::uint64_t clipped = 0;
};

constexpr auto cut_stencil() {
    std::array<std::uint8_t, 1000> table{};
    for (int left = 0; left < 10; ++left) {
        for (int center = 0; center < 10; ++center) {
            for (int right = 0; right < 10; ++right) {
                const auto index = (100 * static_cast<std::size_t>(left)) +
                                   (10 * static_cast<std::size_t>(center)) +
                                   static_cast<std::size_t>(right);
                // The receiving aperture is ordered from the units end.
                const int physical_left = right;
                const int physical_right = left;
                table[index] = static_cast<std::uint8_t>(
                    relative_cell(2, 5, physical_left, center, physical_right));
            }
        }
    }
    return table;
}

// Exact literal prefix followed by LSD-first collared pairs. The two buffer
// lengths, literal cells and clipped pair cells are independently bounded.
inline C0PointedAperture
c0_pointed_aperture(std::string_view source, std::size_t offset,
                    std::size_t width, bool birth, std::size_t halo,
                    std::size_t pairs, std::size_t stop, std::uint64_t cap,
                    bool retain_source = false) {
    if (source.size() < 5 || source.size() > width || offset > 4096 ||
        width > 4096 || stop < 4 || stop > halo || halo > width ||
        pairs > 16384 || cap > (std::uint64_t{8} * 1024U * 1024U) ||
        source.front() == 0 || source.back() == 0 ||
        std::any_of(source.begin(), source.end(), [](char digit) {
            return static_cast<unsigned char>(digit) > 9U;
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
            next[index] = static_cast<std::uint8_t>(merged % 10);
            carry = merged / 10;
        }
        if (carry != 0) {
            if (next.size() == width) {
                throw std::invalid_argument(
                    "C0 literal aperture width exceeded");
            }
            next.push_back(static_cast<std::uint8_t>(carry));
        }
        row.swap(next);
    }
    if (row.size() != width || (row.front() >= 5) != birth) {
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
