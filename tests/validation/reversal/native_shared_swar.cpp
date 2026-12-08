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

int main() try {
    constexpr Word input = 0x0123456789abcdefULL;
    for (unsigned width = 0; width <= 64; ++width) {
        Word expected = 0;
        for (unsigned bit = 0; bit < width; ++bit) {
            expected |= Word{1} << bit;
        }
        check(bitplane_word::ones(width) == expected);
    }
    check(bitplane_word::ones(72U) == ~Word{0});
    check(bitplane_word::byte_lane_ones(9U) == 0x0101010101010101ULL);
    check(bitplane_word::reflect_bytes(input, 9U) == 0xefcdab8967452301ULL);
    Word reversed = 0;
    for (unsigned bit = 0; bit < 64; ++bit) {
        reversed |= ((input >> bit) & 1U) << (63U - bit);
    }
    check(bitplane_word::reverse_bits(input) == reversed);
    // Every source bit has an independently known physical destination.
    for (unsigned bit = 0; bit < 64; ++bit) {
        const Word basis = Word{1} << bit;
        check(bitplane_word::reverse_bits(basis) == (Word{1} << (63U - bit)));
        check(bitplane_word::reverse_bits(~basis) == ~(Word{1} << (63U - bit)));
    }
    Word swapped = 0;
    for (unsigned index = 0; index < 8; ++index) {
        swapped |= ((input >> (8U * index)) & 255U) << (8U * (7U - index));
    }
    check(bitplane_word::byte_swap(input) == swapped);

    for (unsigned count = 0; count <= 8; ++count) {
        Word expected = 0;
        Word lane_ones = 0;
        for (unsigned index = 0; index < count; ++index) {
            expected |= ((input >> (8U * index)) & 255U)
                        << (8U * (count - 1U - index));
            lane_ones |= Word{1} << (8U * index);
        }
        check(bitplane_word::reflect_bytes(input, count) == expected);
        check(bitplane_word::byte_lane_ones(count) == lane_ones);
        check(causal_add::wide::moore::ones(static_cast<int>(count)) ==
              lane_ones);
        check(causal_add::wide::reflect(input, static_cast<int>(count)) ==
              expected);
    }

    // Each inlet must follow the exact ordered decimal carry relation.
    constexpr std::array<int, 8> columns{4, 9, 17, 9, 0, 18, 9, 3};
    for (int count = 1; count <= 8; ++count) {
        Word packed = 0;
        for (int index = 0; index < count; ++index) {
            packed |= Word(columns[static_cast<unsigned>(index)])
                      << (8U * static_cast<unsigned>(index));
        }
        const auto banks = causal_add::wide::banks(packed, count);
        for (int inlet = 0; inlet <= 1; ++inlet) {
            int carry = inlet;
            const auto forward = causal_add::wide::sweep(banks, count, inlet);
            for (int index = 0; index < count; ++index) {
                check(int((forward.in >> (8U * static_cast<unsigned>(index))) &
                          1U) == carry);
                carry = (columns[static_cast<unsigned>(index)] + carry) / 10;
            }
            check(forward.exit == carry);
            carry = inlet;
            const auto backward =
                causal_add::wide::reverse_sweep(banks, count, inlet);
            for (int index = count - 1; index >= 0; --index) {
                check(int((backward.in >> (8U * static_cast<unsigned>(index))) &
                          1U) == carry);
                carry = (columns[static_cast<unsigned>(index)] + carry) / 10;
            }
            check(backward.exit == carry);
        }
    }
} catch (const std::runtime_error &error) {
    std::fputs(error.what(), stderr);
    std::fputc('\n', stderr);
    return 1;
}
