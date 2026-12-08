#ifndef NUMBER_COMPILER_BITPLANE_WORD_HPP
#define NUMBER_COMPILER_BITPLANE_WORD_HPP
#include <cstdint>
namespace bitplane_word {
using Word = std::uint64_t;
// A mask contains only lanes present in the storage word.
constexpr Word ones(unsigned width) {
    return width >= 64U ? ~Word{0} : (Word{1} << width) - 1U;
}

constexpr Word byte_lane_ones(unsigned count) {
    return 0x0101010101010101ULL & ones(count < 8U ? count * 8U : 64U);
}

constexpr Word byte_swap(Word word) {
    word = ((word & 0x00ff00ff00ff00ffULL) << 8U) |
           ((word >> 8U) & 0x00ff00ff00ff00ffULL);
    word = ((word & 0x0000ffff0000ffffULL) << 16U) |
           ((word >> 16U) & 0x0000ffff0000ffffULL);
    return (word << 32U) | (word >> 32U);
}

// Reverse the active low bytes while preserving each byte's bit order.
constexpr Word reflect_bytes(Word word, unsigned count) {
    const unsigned active = count < 8U ? count : 8U;
    return active == 0U
               ? 0U
               : byte_swap(word & ones(active * 8U)) >> (8U * (8U - active));
}

constexpr Word reverse_bits(Word word) {
    word = ((word >> 1U) & 0x5555555555555555ULL) |
           ((word & 0x5555555555555555ULL) << 1U);
    word = ((word >> 2U) & 0x3333333333333333ULL) |
           ((word & 0x3333333333333333ULL) << 2U);
    word = ((word >> 4U) & 0x0f0f0f0f0f0f0f0fULL) |
           ((word & 0x0f0f0f0f0f0f0f0fULL) << 4U);
    return byte_swap(word);
}

} // namespace bitplane_word
#endif
