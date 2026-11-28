#include "causal_add.hpp"
#include "wide_laurent.hpp"
#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <stdexcept>
#include <string>
#include <vector>
namespace causal_add {
using U = std::uint64_t;
using Word = std::vector<std::uint8_t>;
static void require(bool ok, const char *message) {
    if (!ok) {
        throw std::runtime_error(message);
    }
}

// The inverse EQ walk carries forward and reverse inlets around the four
// physical phases (10, 00, 01, 11). Bind the reversed midpoint residue while
// opening each checked source pair. A failed or nonclosing walk publishes
// nothing and leaves the original folded source available to the wide band.
static std::optional<int> inverse_eq_midpoint(const Word &half, int center) {
    if (center >= 0 || half.size() < 4 || half.front() != 4U) {
        return std::nullopt;
    }
    constexpr int forward[] = {1, 0, 0, 1};
    constexpr int reverse[] = {0, 0, 1, 1};
    int phase = 1;
    U midpoint = 0;
    for (std::size_t i = 0; i < half.size(); ++i) {
        int sum = half[i];
        int next = phase;
        if ((sum == 4 && phase < 2) || (sum == 14 && phase >= 2)) {
            next = (phase + 1) % 4;
        } else if (sum != 9 || (phase & 1) != 0) {
            return std::nullopt;
        }
        midpoint +=
            static_cast<U>(wide::d(sum, reverse[next])) * wide::power10(i);
        midpoint += static_cast<U>(wide::d(sum, forward[phase])) *
                    wide::power10(2 * half.size() - 1 - i);
        phase = next;
    }
    if ((phase & 1) == 0) {
        return std::nullopt;
    }
    return static_cast<int>(midpoint % wide::modulus);
}

LaurentProjection project_laurent(const std::string &source, U steps) {
    require(!source.empty() && steps <= 16384 && source.size() <= 20000 - steps,
            "invalid Laurent source extent");
    require(source.front() != '0' || source.size() == 1,
            "noncanonical Laurent source");
    LaurentProjection out;
    Word half(source.size() / 2);
    for (std::size_t i = 0; i < source.size(); ++i) {
        int a = source[i] - '0', b = source[source.size() - 1 - i] - '0';
        require(a >= 0 && a <= 9 && b >= 0 && b <= 9,
                "invalid Laurent source digit");
        out.source = wide::mod((10 * out.source) + a);
        out.source_reverse = wide::mod((10 * out.source_reverse) + b);
        if (i < half.size()) {
            half[i] = static_cast<std::uint8_t>(a + b);
        }
    }
    out.forward = out.first = out.source;
    out.reverse = out.source_reverse;
    if (source == "0" || (steps == 0U)) {
        return out;
    }
    int center = ((source.size() % 2) != 0U) ? source[half.size()] - '0' : -1;
    if (steps >= 2U) {
        if (const auto middle = inverse_eq_midpoint(half, center)) {
            // The admitted second endpoint consists entirely of nines.
            const int endpoint = wide::mod(
                static_cast<std::int64_t>(wide::power10(source.size())) - 1);
            out.second = wide::mod(*middle - out.source);
            out.first = wide::mod(out.source + endpoint - *middle);
            out.forward = out.reverse = endpoint;
            ++out.work.bands;
            std::fill(half.begin(), half.end(), std::uint8_t{18});
            steps -= 2U;
        }
    }
    wide::advance_weighted(half, center, steps, out);
    return out;
}
} // namespace causal_add
