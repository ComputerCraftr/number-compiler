#ifndef NUMBER_COMPILER_PERIODIC_H_RESPONSE_HPP
#define NUMBER_COMPILER_PERIODIC_H_RESPONSE_HPP

#include "open_even_h.hpp"
#include <cstddef>
#include <string>
#include <string_view>

namespace periodic_h_response {
struct Work {
    unsigned prefix_scans{};
    unsigned period_scans{};
    unsigned cell_checks{};
    unsigned skipped_pairs{};
    unsigned compositions{};
    unsigned cropped_digits{};
};

inline bool compose(const std::string &window, std::size_t prefix,
                    unsigned pairs, int radix, int multiplier,
                    std::string &cropped, Work &work) {
    work.prefix_scans =
        static_cast<unsigned>(prefix + (prefix < window.size() ? 1U : 0U));
    const auto length = cropped.size();
    if (pairs < 2U || length < 2U || pairs >= length || prefix <= pairs) {
        return false;
    }
    bool periodic = true;
    for (std::size_t index = 2; index < length; ++index) {
        ++work.period_scans;
        periodic = (cropped[index] == cropped[index - 2U]) && periodic;
    }
    if (!periodic) {
        return false;
    }
    const char first = cropped[0], second = cropped[1];
    const auto cell = [radix, multiplier](char left, char middle, char right) {
        const char triple[] = {left, middle, right};
        return open_even_h::apply(std::string_view(triple, 3), radix,
                                  multiplier, false)
            .digits[0];
    };
    const char front = cell(0, 0, first);
    const char initial = cell(0, first, second);
    const char odd_phase = cell(second, first, second);
    const char even_phase = cell(first, second, first);
    work.cell_checks = 4U;
    if (front != 0 || initial != first || odd_phase != first ||
        even_phase != second) {
        return false;
    }
    cropped.resize(length - pairs);
    work.skipped_pairs = pairs;
    work.compositions = 1U;
    work.cropped_digits = pairs;
    return true;
}
} // namespace periodic_h_response
#endif
