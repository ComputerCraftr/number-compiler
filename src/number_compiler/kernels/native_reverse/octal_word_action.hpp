#ifndef NUMBER_COMPILER_NATIVE_REVERSE_OCTAL_WORD_ACTION_HPP
#define NUMBER_COMPILER_NATIVE_REVERSE_OCTAL_WORD_ACTION_HPP

#include <array>
#include <bit>
#include <cstdint>
#include <stdexcept>

namespace octal_word {
inline constexpr int paired_inlet_count = 27;
inline constexpr int max_word_digits = 20;
inline constexpr int paired_mode = 93;
inline constexpr int nine_radix = 9;
struct Row {
    std::uint64_t digits;
    unsigned outlet, extent;
};
struct Action {
    std::array<Row, paired_inlet_count> rows{};
    unsigned count{};
};

struct GeometryRequest {
    std::uint64_t occupied;
    unsigned width;
    unsigned mode;
};
struct Geometry {
    unsigned bits;
    std::uint64_t mask;
};

inline Geometry geometry(GeometryRequest request) {
    const auto occupied = request.occupied;
    const auto width = request.width;
    const auto mode = request.mode;
    if (width < 1 || width > max_word_digits ||
        (mode != 2 && mode != 3 && mode != paired_mode)) {
        throw std::invalid_argument("invalid octal word action geometry");
    }
    const unsigned bits = 3 * width;
    const std::uint64_t mask = (std::uint64_t{1} << bits) - 1;
    if ((occupied & ~mask) != 0) {
        throw std::invalid_argument("octal word outside admitted extent");
    }
    return {bits, mask};
}

inline Row one_row(std::uint64_t source, Geometry bounds,
                   std::uint64_t reflected, unsigned mode, unsigned inlet) {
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
    const auto bounds = geometry({source | reflected, width, mode});
    if (mode == paired_mode || inlet >= mode) {
        throw std::invalid_argument("invalid selected octal carry inlet");
    }
    return one_row(source, bounds, reflected, mode, inlet);
}
// One native word holds at most twenty octal columns. The full products
// by nine and three (including their incoming carries) fit in uint64_t.
// Each row is an ordered, correlated response to one legal carry inlet.
inline Action compile(std::uint64_t source, std::uint64_t reflected,
                      unsigned width, unsigned mode) {
    const auto bounds = geometry({source | reflected, width, mode});
    const auto bits = bounds.bits;
    const auto mask = bounds.mask;
    Action result;
    result.count = mode == paired_mode ? paired_inlet_count : mode;
    if (mode != paired_mode) {
        // These tiny physical leaves retain the direct word multiplication.
        // The hardware addition propagates the inlet through runs of sevens.
        for (unsigned inlet = 0; inlet < result.count; ++inlet) {
            result.rows[inlet] =
                one_row(source, bounds, reflected, mode, inlet);
        }
    } else {
        // The paired control has independent nine and three receiving ports.
        // Compute each inlet correction once before combining ordered rows.
        const std::uint64_t nine = 9 * reflected;
        const std::uint64_t three = 3 * reflected;
        const std::uint64_t baseline = nine ^ three;
        std::array<std::uint64_t, nine_radix> nine_change{};
        std::array<std::uint64_t, 3> three_change{};
        std::array<unsigned, nine_radix> nine_outlet{};
        std::array<unsigned, 3> three_outlet{};
        for (unsigned inlet = 0; inlet < nine_radix; ++inlet) {
            const auto corrected = nine + inlet;
            nine_change[inlet] = nine ^ corrected;
            nine_outlet[inlet] = static_cast<unsigned>(corrected >> bits);
        }
        for (unsigned inlet = 0; inlet < 3; ++inlet) {
            const auto corrected = three + inlet;
            three_change[inlet] = three ^ corrected;
            three_outlet[inlet] = static_cast<unsigned>(corrected >> bits);
        }
        for (unsigned first = 0; first < nine_radix; ++first) {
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
