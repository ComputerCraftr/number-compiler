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

constexpr int decimal_base = 10;
constexpr int half_base = decimal_base / 2;
constexpr int states = decimal_base * decimal_base;
constexpr unsigned support_bits = 14;
struct Boundary {
    int west;
    int south;
};

static std::pair<int, int> literal(int phase, Boundary boundary) {
    auto [west, south] = boundary;
    std::array<int, 4> inlet{};
    std::array<int, 4> row{};
    std::array<int, 4> east{};
    const auto radix = [phase](std::size_t position) {
        return (position + static_cast<std::size_t>(phase)) % 2 == 0 ? half_base
                                                                     : 2;
    };
    for (std::size_t pos = 0; pos < 4; ++pos) {
        const int base = radix(pos);
        inlet[pos] = west % base;
        row[pos] = south % (decimal_base / base);
        west /= base;
        south /= decimal_base / base;
    }
    for (std::size_t pos = 0; pos < 4; ++pos) {
        int carry = inlet[pos];
        for (std::size_t col = 0; col < 4; ++col) {
            const bool odd = radix(pos + col) == 2;
            const int value =
                odd ? (2 * row[col]) + carry : (2 * carry) + row[col];
            carry = odd ? value % half_base : value / half_base;
            row[col] = odd ? value / half_base : value % half_base;
        }
        east[pos] = carry;
    }
    int right = 0;
    int top = 0;
    for (std::size_t pos = 4; pos-- > 0;) {
        const int base = radix(pos);
        right = (right * base) + east[pos];
        top = (top * (decimal_base / base)) + row[pos];
    }
    return {right, top};
}

static void reject_zero_multiplier() {
    try {
        static_cast<void>(reflected_multiply::Table({4, 0}));
    } catch (const std::runtime_error &) {
        return;
    }
    throw std::runtime_error("zero multiplier admitted");
}

static void check_partial_support(int phase) {
    for (std::uint16_t mask = 1; mask < (1U << support_bits); ++mask) {
        const auto face = c0::expand_support({mask, phase});
        if (c0::compact_support({face, phase}) != mask) {
            throw std::runtime_error("partial face support was not preserved");
        }
        const int rank = c0::exact_rank({face, phase});
        if (rank >= 0 && c0::unpack_rank({rank, phase}) != face) {
            throw std::runtime_error("partial support aliased exact rank");
        }
    }
}

int main() try {
    reject_zero_multiplier();
    const reflected_multiply::Table table({4, 2});
    for (int phase = 0; phase < 2; ++phase) {
        for (int west = 0; west < states; ++west) {
            const auto exact = c0::unpack_rank({west, phase});
            if (c0::exact_rank({exact, phase}) != west ||
                c0::expand_support(
                    {c0::compact_support({exact, phase}), phase}) != exact) {
                throw std::runtime_error("exact rank or compact support");
            }
            for (int south = 0; south < states; ++south) {
                const auto packed =
                    phase == 0
                        ? reflected_multiply::packed_rectangle<4, 4, 0>(west,
                                                                        south)
                        : reflected_multiply::packed_rectangle<4, 4, 1>(west,
                                                                        south);
                const auto answer = literal(phase, {west, south});
                if (packed != reflected_multiply::Table::code(answer.first,
                                                              answer.second) ||
                    table.eval(phase, {west, south}) != answer) {
                    throw std::runtime_error(
                        "atlas differs from literal boundary");
                }
            }
        }
        check_partial_support(phase);
    }
} catch (const std::exception &error) {
    std::cerr << error.what() << '\n';
    return 1;
}
