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

struct Aperture {
    std::size_t prefix;
    unsigned pairs;
};
inline bool compose(const std::string &window, Aperture aperture, int radix,
                    int multiplier, std::string &cropped, Work &work) {
    const auto [prefix, pairs] = aperture;
    work.prefix_scans =
        static_cast<unsigned>(prefix + (prefix < window.size() ? 1U : 0U));
    const auto length = cropped.size();
    if (pairs < 2U || length < 2U || pairs >= length || prefix <= pairs) {
        return false;
    }
    std::size_t period = 0U;
    for (std::size_t candidate = 2U; candidate <= 4U && candidate <= length;
         ++candidate) {
        bool matches = true;
        for (std::size_t index = candidate; index < length; ++index) {
            ++work.period_scans;
            matches = (cropped[index] == cropped[index - candidate]) && matches;
        }
        if (matches) {
            period = candidate;
            break;
        }
    }
    const auto cell = [radix, multiplier](char left, char middle, char right) {
        const char triple[] = {left, middle, right};
        return open_even_h::apply(std::string_view(triple, 3), radix,
                                  multiplier, false)
            .digits[0];
    };
    bool stable = cell(0, 0, cropped[0]) == 0;
    stable = (cell(0, cropped[0], cropped[1]) == cropped[0]) && stable;
    work.cell_checks = 2U;
    if (period == 0U) {
        // The entire finite ordered word is stationary under the open H
        // stencil; each step removes only the last digit and one left zero.
        for (std::size_t index = 1U; index + 1U < length; ++index) {
            stable = (cell(cropped[index - 1U], cropped[index],
                           cropped[index + 1U]) == cropped[index]) &&
                     stable;
            ++work.cell_checks;
        }
    } else {
        for (std::size_t index = 0U; index < period; ++index) {
            const char left = cropped[(index + period - 1U) % period];
            const char middle = cropped[index];
            const char right = cropped[(index + 1U) % period];
            stable = (cell(left, middle, right) == middle) && stable;
            ++work.cell_checks;
        }
    }
    if (!stable) {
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
