#include "c0_diagonal_aperture.hpp"
#include "diagonal_actions.hpp"
#include <array>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <iostream>
#include <stdexcept>
#include <utility>

namespace c0 = reflected_multiply::c0_diagonal;

static std::pair<int, int> literal(int phase, int west, int south) {
    std::array<int, 4> inlet{}, row{}, east{};
    const auto radix = [phase](std::size_t position) {
        return (position + static_cast<std::size_t>(phase)) % 2 == 0 ? 5 : 2;
    };
    for (std::size_t pos = 0; pos < 4; ++pos) {
        const int base = radix(pos);
        inlet[pos] = west % base;
        row[pos] = south % (10 / base);
        west /= base;
        south /= 10 / base;
    }
    for (std::size_t pos = 0; pos < 4; ++pos) {
        int carry = inlet[pos];
        for (std::size_t col = 0; col < 4; ++col) {
            const bool odd = radix(pos + col) == 2;
            const int value =
                odd ? (2 * row[col]) + carry : (2 * carry) + row[col];
            carry = odd ? value % 5 : value / 5;
            row[col] = odd ? value / 5 : value % 5;
        }
        east[pos] = carry;
    }
    int right = 0, top = 0;
    for (std::size_t pos = 4; pos-- > 0;) {
        const int base = radix(pos);
        right = (right * base) + east[pos];
        top = (top * (10 / base)) + row[pos];
    }
    return {right, top};
}

int main() try {
    const reflected_multiply::Table table(4, 2);
    for (int phase = 0; phase < 2; ++phase) {
        for (int west = 0; west < 100; ++west) {
            const auto exact = c0::unpack_rank(west, phase);
            if (c0::exact_rank(exact, phase) != west ||
                c0::expand_support(c0::compact_support(exact, phase), phase) !=
                    exact) {
                throw std::runtime_error("exact rank or compact support");
            }
            for (int south = 0; south < 100; ++south) {
                const auto packed =
                    phase == 0
                        ? reflected_multiply::packed_rectangle<4, 4, 0>(west,
                                                                        south)
                        : reflected_multiply::packed_rectangle<4, 4, 1>(west,
                                                                        south);
                const auto answer = literal(phase, west, south);
                if (packed != reflected_multiply::Table::code(answer.first,
                                                              answer.second) ||
                    table.eval(phase, west, south) != answer) {
                    throw std::runtime_error(
                        "atlas differs from literal boundary");
                }
            }
        }
        for (std::uint16_t mask = 1; mask < (1U << 14U); ++mask) {
            const auto face = c0::expand_support(mask, phase);
            if (c0::compact_support(face, phase) != mask) {
                throw std::runtime_error(
                    "partial face support was not preserved");
            }
            const int rank = c0::exact_rank(face, phase);
            if (rank >= 0 && c0::unpack_rank(rank, phase) != face) {
                throw std::runtime_error("partial support aliased exact rank");
            }
        }
    }
} catch (const std::exception &error) {
    std::cerr << error.what() << '\n';
    return 1;
}
