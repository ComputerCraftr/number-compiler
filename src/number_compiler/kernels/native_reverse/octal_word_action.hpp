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

struct Geometry {
    unsigned bits;
    std::uint64_t mask;
};

inline Geometry geometry(std::uint64_t source, std::uint64_t reflected,
                         unsigned width, unsigned mode) {
    if (width < 1 || width > 20 || (mode != 2 && mode != 3 && mode != 93)) {
        throw std::invalid_argument("invalid octal word action geometry");
    }
    const unsigned bits = 3 * width;
    const std::uint64_t mask = (std::uint64_t{1} << bits) - 1;
    if (((source | reflected) & ~mask) != 0) {
        throw std::invalid_argument("octal word outside admitted extent");
    }
    return {bits, mask};
}

inline Row one_row(std::uint64_t source, std::uint64_t reflected, unsigned mode,
                   unsigned inlet, Geometry bounds) {
    const auto product = (mode * reflected) + inlet;
    const auto digits = (source ^ product) & bounds.mask;
    return {
        digits,
        static_cast<unsigned>(product >> bounds.bits),
        static_cast<unsigned>((std::bit_width(digits) + 2) / 3),
    };
}

// The fixed-marker proposal supplies one inlet; its witness is checked later.
inline Row selected(std::uint64_t source, std::uint64_t reflected,
                    unsigned width, unsigned mode, unsigned inlet) {
    const auto bounds = geometry(source, reflected, width, mode);
    if (mode == 93 || inlet >= mode) {
        throw std::invalid_argument("invalid selected octal carry inlet");
    }
    return one_row(source, reflected, mode, inlet, bounds);
}
// One native word holds at most twenty octal columns. The full products
// by nine and three (including their incoming carries) fit in uint64_t.
// Each row is an ordered, correlated response to one legal carry inlet.
inline Action compile(std::uint64_t source, std::uint64_t reflected,
                      unsigned width, unsigned mode) {
    const auto bounds = geometry(source, reflected, width, mode);
    const auto bits = bounds.bits;
    const auto mask = bounds.mask;
    Action result;
    result.count = mode == 93 ? 27 : mode;
    if (mode != 93) {
        // These tiny physical leaves retain the direct word multiplication.
        // The hardware addition propagates the inlet through runs of sevens.
        for (unsigned inlet = 0; inlet < result.count; ++inlet) {
            result.rows[inlet] =
                one_row(source, reflected, mode, inlet, bounds);
        }
    } else {
        // The paired control has independent nine and three receiving ports.
        // Compute each inlet correction once before combining ordered rows.
        const std::uint64_t nine = 9 * reflected;
        const std::uint64_t three = 3 * reflected;
        const std::uint64_t baseline = nine ^ three;
        std::array<std::uint64_t, 9> nine_change{};
        std::array<std::uint64_t, 3> three_change{};
        std::array<unsigned, 9> nine_outlet{};
        std::array<unsigned, 3> three_outlet{};
        for (unsigned inlet = 0; inlet < 9; ++inlet) {
            const auto corrected = nine + inlet;
            nine_change[inlet] = nine ^ corrected;
            nine_outlet[inlet] = static_cast<unsigned>(corrected >> bits);
        }
        for (unsigned inlet = 0; inlet < 3; ++inlet) {
            const auto corrected = three + inlet;
            three_change[inlet] = three ^ corrected;
            three_outlet[inlet] = static_cast<unsigned>(corrected >> bits);
        }
        for (unsigned first = 0; first < 9; ++first) {
            for (unsigned second = 0; second < 3; ++second) {
                const std::uint64_t digits =
                    (baseline ^ nine_change[first] ^ three_change[second]) &
                    mask;
                result.rows[(3 * first) + second] = {
                    digits,
                    (3 * nine_outlet[first]) + three_outlet[second],
                    static_cast<unsigned>((std::bit_width(digits) + 2) / 3),
                };
            }
        }
    }
    return result;
}
} // namespace octal_word
#endif
