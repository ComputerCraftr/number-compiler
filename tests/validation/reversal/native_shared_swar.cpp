#include "bitplane_word.hpp"
#include "wide_laurent.hpp"
#include "wide_moore.hpp"

#include <array>
#include <cstdint>
#include <cstdio>
#include <stdexcept>

namespace {
using Word = std::uint64_t;

void check(bool condition) {
    if (!condition) {
        throw std::runtime_error("shared word primitive mismatch");
    }
}
} // namespace

namespace {
constexpr Word input = 0x0123456789abcdefULL;
constexpr unsigned word_width = 64;
constexpr unsigned lane_width = 8;
constexpr unsigned lane_count = word_width / lane_width;
constexpr unsigned excess_lanes = lane_count + 1;
constexpr unsigned byte_mask = 255;
constexpr Word full_lanes = 0x0101010101010101ULL;
constexpr Word swapped_input = 0xefcdab8967452301ULL;
constexpr int decimal_base = 10;

void check_bits() {
    for (unsigned width = 0; width <= word_width; ++width) {
        Word expected = 0;
        for (unsigned bit = 0; bit < width; ++bit) {
            expected |= Word{1} << bit;
        }
        check(bitplane_word::ones(width) == expected);
    }
    check(bitplane_word::ones((word_width + lane_width)) == ~Word{0});
    check(bitplane_word::byte_lane_ones(excess_lanes) == full_lanes);
    check(bitplane_word::reflect_bytes({input, excess_lanes}) == swapped_input);
    Word reversed = 0;
    for (unsigned bit = 0; bit < word_width; ++bit) {
        reversed |= ((input >> bit) & 1U) << (word_width - 1U - bit);
    }
    check(bitplane_word::reverse_bits(input) == reversed);
    // Every source bit has an independently known physical destination.
    for (unsigned bit = 0; bit < word_width; ++bit) {
        const Word basis = Word{1} << bit;
        check(bitplane_word::reverse_bits(basis) ==
              (Word{1} << (word_width - 1U - bit)));
        check(bitplane_word::reverse_bits(~basis) ==
              ~(Word{1} << (word_width - 1U - bit)));
    }
}
void check_bytes() {
    Word swapped = 0;
    for (unsigned index = 0; index < lane_count; ++index) {
        swapped |= ((input >> (lane_width * index)) & byte_mask)
                   << (lane_width * (lane_count - 1U - index));
    }
    check(bitplane_word::byte_swap(input) == swapped);

    for (unsigned count = 0; count <= lane_count; ++count) {
        Word expected = 0;
        Word lane_ones = 0;
        for (unsigned index = 0; index < count; ++index) {
            expected |= ((input >> (lane_width * index)) & byte_mask)
                        << (lane_width * (count - 1U - index));
            lane_ones |= Word{1} << (lane_width * index);
        }
        check(bitplane_word::reflect_bytes({input, count}) == expected);
        check(bitplane_word::byte_lane_ones(count) == lane_ones);
        check(causal_add::wide::moore::ones(static_cast<int>(count)) ==
              lane_ones);
        check(causal_add::wide::reflect(input, static_cast<int>(count)) ==
              expected);
    }
}
void check_carries() {
    // Each inlet must follow the exact ordered decimal carry relation.
    constexpr std::array<int, lane_count> columns{4, 9, 17, 9, 0, 18, 9, 3};
    for (int count = 1; count <= static_cast<int>(lane_count); ++count) {
        Word packed = 0;
        for (int index = 0; index < count; ++index) {
            packed |= Word(columns[static_cast<unsigned>(index)])
                      << (lane_width * static_cast<unsigned>(index));
        }
        const auto banks = causal_add::wide::banks({packed, count});
        for (int inlet = 0; inlet <= 1; ++inlet) {
            int carry = inlet;
            const auto forward = causal_add::wide::sweep({banks, count, inlet});
            for (int index = 0; index < count; ++index) {
                check(int((forward.in >>
                           (lane_width * static_cast<unsigned>(index))) &
                          1U) == carry);
                carry = (columns[static_cast<unsigned>(index)] + carry) /
                        decimal_base;
            }
            check(forward.exit == carry);
            carry = inlet;
            const auto backward =
                causal_add::wide::reverse_sweep(banks, count, inlet);
            for (int index = count - 1; index >= 0; --index) {
                check(int((backward.in >>
                           (lane_width * static_cast<unsigned>(index))) &
                          1U) == carry);
                carry = (columns[static_cast<unsigned>(index)] + carry) /
                        decimal_base;
            }
            check(backward.exit == carry);
        }
    }
}
} // namespace
int main() try {
    check_bits();
    check_bytes();
    check_carries();
} catch (const std::runtime_error &error) {
    std::fputs(error.what(), stderr);
    std::fputc('\n', stderr);
    return 1;
}
