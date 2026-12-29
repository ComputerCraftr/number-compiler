#ifndef NUMBER_COMPILER_BITPLANE_WORD_HPP
#define NUMBER_COMPILER_BITPLANE_WORD_HPP
#include <cstdint>
#include <limits>
namespace bitplane_word {
using Word = std::uint64_t;
constexpr unsigned word_bits = std::numeric_limits<Word>::digits;
constexpr unsigned bits_per_byte = 8U;
constexpr unsigned bytes_per_word = word_bits / bits_per_byte;
constexpr unsigned half_word_bits = word_bits / 2U;
constexpr unsigned two_byte_bits = bits_per_byte * 2U;
constexpr Word byte_lane_low_bits = 0x0101010101010101ULL;
constexpr Word alternating_bytes = 0x00ff00ff00ff00ffULL;
constexpr Word alternating_half_words = 0x0000ffff0000ffffULL;
constexpr Word alternating_bits = 0x5555555555555555ULL;
constexpr Word alternating_bit_pairs = 0x3333333333333333ULL;
constexpr Word alternating_nibbles = 0x0f0f0f0f0f0f0f0fULL;
static_assert(word_bits == bits_per_byte * bytes_per_word);
// A mask contains only lanes present in the storage word.
constexpr Word ones(unsigned width) {
    return width >= word_bits ? ~Word{0} : (Word{1} << width) - 1U;
}

constexpr Word byte_lane_ones(unsigned count) {
    return byte_lane_low_bits &
           ones(count < bytes_per_word ? count * bits_per_byte : word_bits);
}

constexpr Word byte_swap(Word word) {
    word = ((word & alternating_bytes) << bits_per_byte) |
           ((word >> bits_per_byte) & alternating_bytes);
    word = ((word & alternating_half_words) << two_byte_bits) |
           ((word >> two_byte_bits) & alternating_half_words);
    return (word << half_word_bits) | (word >> half_word_bits);
}

struct ByteReflection {
    Word word;
    unsigned count;
};

// Reverse the active low bytes while preserving each byte's bit order.
constexpr Word reflect_bytes(const ByteReflection &input) {
    const unsigned active =
        input.count < bytes_per_word ? input.count : bytes_per_word;
    return active == 0U
               ? 0U
               : byte_swap(input.word & ones(active * bits_per_byte)) >>
                     (bits_per_byte * (bytes_per_word - active));
}

constexpr Word reverse_bits(Word word) {
    word =
        ((word >> 1U) & alternating_bits) | ((word & alternating_bits) << 1U);
    word = ((word >> 2U) & alternating_bit_pairs) |
           ((word & alternating_bit_pairs) << 2U);
    word = ((word >> 4U) & alternating_nibbles) |
           ((word & alternating_nibbles) << 4U);
    return byte_swap(word);
}

} // namespace bitplane_word
#endif
