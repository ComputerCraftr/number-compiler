#ifndef NUMBER_COMPILER_NATIVE_REVERSE_OCTAL_WORD_ACTION_HPP
#define NUMBER_COMPILER_NATIVE_REVERSE_OCTAL_WORD_ACTION_HPP

#include <array>
#include <bit>
#include <cstdint>
#include <stdexcept>

namespace octal_word {
struct Row {
    std::uint64_t digits;
    unsigned outlet, extent;
};
struct Action {
    std::array<Row, 27> rows{};
    unsigned count{};
};
// One native word holds at most twenty octal columns. The full products
// by nine and three (including their incoming carries) fit in uint64_t.
// Each row is an ordered, correlated response to one legal carry inlet.
inline Action compile(std::uint64_t source, std::uint64_t reflected,
                      unsigned width, unsigned mode) {
    if (width < 1 || width > 20 || (mode != 2 && mode != 3 && mode != 93)) {
        throw std::invalid_argument("invalid octal word action geometry");
    }
    const unsigned bits = 3 * width;
    const std::uint64_t mask = (std::uint64_t{1} << bits) - 1;
    if (((source | reflected) & ~mask) != 0) {
        throw std::invalid_argument("octal word outside admitted extent");
    }
    Action result;
    result.count = mode == 93 ? 27 : mode;
    for (unsigned inlet = 0; inlet < result.count; ++inlet) {
        std::uint64_t out;
        unsigned carry;
        if (mode == 93) {
            const auto nine = (9 * reflected) + (inlet / 3);
            const auto three = (3 * reflected) + (inlet % 3);
            out = (nine ^ three) & mask;
            carry =
                static_cast<unsigned>((3 * (nine >> bits)) + (three >> bits));
        } else {
            const auto product = (mode * reflected) + inlet;
            out = (source ^ product) & mask;
            carry = static_cast<unsigned>(product >> bits);
        }
        result.rows[inlet] = {
            out,
            carry,
            static_cast<unsigned>((std::bit_width(out) + 2) / 3),
        };
    }
    return result;
}
} // namespace octal_word
#endif
