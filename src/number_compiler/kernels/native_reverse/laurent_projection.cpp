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
constexpr int kResetMinimumTicks = 8;
constexpr int kInverseResetHigh = 14;
constexpr int kMaximumSteps = 16384;
constexpr int kMaximumExtent = 20000;
constexpr int kMaxPairSum = 18;
using U = std::uint64_t;
using Word = std::vector<std::uint8_t>;
static void require(bool ok, const char *message) {
    if (!ok) {
        throw std::runtime_error(message);
    }
}

struct ResetInterior {
    std::size_t cut;
    std::size_t removed;
    int digit;
};

static std::optional<ResetInterior> resetting_interior(const Word &half,
                                                       U steps) {
    const auto collar = static_cast<std::size_t>(steps) + 2;
    if (steps < kResetMinimumTicks || half.size() < 4 * collar) {
        return std::nullopt;
    }
    std::size_t start = 0;
    std::size_t best = 0;
    std::optional<ResetInterior> result;
    for (std::size_t end = 2; end <= half.size(); ++end) {
        if (end < half.size() && half[end] == half[end - 2]) {
            continue;
        }
        const auto length = end - start;
        if (length >= 4 * collar && length > best) {
            const int first_sum = half[start];
            const int second_sum = half[start + 1];
            const int digit =
                wide::emit_digit(first_sum, static_cast<int>(second_sum > 9));
            if (first_sum != wide::kPropagateSum &&
                second_sum != wide::kPropagateSum &&
                digit ==
                    wide::emit_digit(
                        second_sum,
                        static_cast<int>(first_sum > wide::kPropagateSum))) {
                // The collars retain a reset on either side of the cut at
                // every tick. A growing step can move the cut one cell.
                const auto interior = length - (2 * collar);
                result = ResetInterior{
                    start + collar,
                    interior - (interior % wide::kDecimalPeriod),
                    digit,
                };
                best = length;
            }
        }
        start = end - 1;
    }
    return result;
}

static void restore_reset_weights(const ResetInterior &interior, U steps,
                                  LaurentProjection &out) {
    constexpr int powers[] = {1, 2, 4, 8, 7, 5};
    const auto emitted = [&](U tick) -> int {
        const int digit = interior.digit;
        return digit == 0 || digit == wide::kPropagateSum
                   ? digit
                   : (digit * powers[(tick - 1) % wide::kDecimalPeriod]) %
                         wide::kPropagateSum;
    };
    std::int64_t odd = 0;
    std::int64_t even = 0;
    for (U tick = 1; tick <= wide::kDecimalPeriod && tick <= steps; ++tick) {
        const auto copies = static_cast<std::int64_t>(1 + ((steps - tick) / 6));
        ((tick % 2 != 0) ? odd : even) += copies * emitted(tick);
    }
    // All inserted positions are positive because the exterior collar is
    // retained. Each six consecutive powers contributes 2310 modulo 1386
    // for both orientations, regardless of center or subsequent births.
    const int factor =
        wide::mod(2 * static_cast<std::int64_t>(interior.removed / 6) * 2310);
    const int delta = wide::mod((even - odd) * factor);
    const int last =
        wide::mod(static_cast<std::int64_t>(emitted(steps)) * factor);
    const bool last_odd = steps % 2 != 0;
    out.first = wide::mod(out.first + delta + (last_odd ? last : 0));
    out.second = wide::mod(out.second - delta + (last_odd ? 0 : last));
    out.forward = wide::mod(out.forward + last);
    out.reverse = wide::mod(out.reverse + last);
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
    unsigned phase = 1;
    U midpoint = 0;
    for (std::size_t position = 0; position < half.size(); ++position) {
        int sum = half[position];
        unsigned next = phase;
        if ((sum == 4 && phase < 2) ||
            (sum == kInverseResetHigh && phase >= 2)) {
            next = (phase + 1) % 4;
        } else if (sum != wide::kPropagateSum || (phase & 1U) != 0U) {
            return std::nullopt;
        }
        midpoint += static_cast<U>(wide::emit_digit(sum, reverse[next])) *
                    wide::power10(position);
        midpoint += static_cast<U>(wide::emit_digit(sum, forward[phase])) *
                    wide::power10((2 * half.size()) - 1 - position);
        phase = next;
    }
    if ((phase & 1U) == 0U) {
        return std::nullopt;
    }
    return static_cast<int>(midpoint % wide::modulus);
}

LaurentProjection project_laurent(const std::string &source, U steps) {
    require(!source.empty() && steps <= kMaximumSteps &&
                source.size() <= kMaximumExtent - steps,
            "invalid Laurent source extent");
    require(source.front() != '0' || source.size() == 1,
            "noncanonical Laurent source");
    LaurentProjection out;
    Word half(source.size() / 2);
    for (std::size_t position = 0; position < source.size(); ++position) {
        const int forward = source[position] - '0';
        const int reverse = source[source.size() - 1 - position] - '0';
        require(forward >= 0 && forward <= wide::kPropagateSum &&
                    reverse >= 0 && reverse <= wide::kPropagateSum,
                "invalid Laurent source digit");
        out.source = wide::mod((wide::kDecimalBase * out.source) + forward);
        out.source_reverse =
            wide::mod((wide::kDecimalBase * out.source_reverse) + reverse);
        if (position < half.size()) {
            half[position] = static_cast<std::uint8_t>(forward + reverse);
        }
    }
    out.forward = out.first = out.source;
    out.reverse = out.source_reverse;
    if (source == "0" || (steps == 0U)) {
        return out;
    }
    int center = ((source.size() % 2) != 0U) ? source[half.size()] - '0' : -1;
    if (const auto interior = resetting_interior(half, steps)) {
        // Remove a whole number of two-column returns and preserve the
        // absolute outer port, center and initial uncontracted residues.
        const auto cut =
            half.begin() + static_cast<Word::difference_type>(interior->cut);
        const auto resume =
            cut + static_cast<Word::difference_type>(interior->removed);
        half.erase(cut, resume);
        wide::advance_weighted({half, center, steps, out});
        restore_reset_weights(*interior, steps, out);
        return out;
    }
    if (steps >= 2U) {
        if (const auto middle = inverse_eq_midpoint(half, center)) {
            // The admitted second endpoint consists entirely of nines.
            const int endpoint = wide::mod(
                static_cast<std::int64_t>(wide::power10(source.size())) - 1);
            out.second = wide::mod(*middle - out.source);
            out.first = wide::mod(out.source + endpoint - *middle);
            out.forward = out.reverse = endpoint;
            ++out.work.bands;
            std::fill(half.begin(), half.end(), std::uint8_t{kMaxPairSum});
            steps -= 2U;
        }
    }
    wide::advance_weighted({half, center, steps, out});
    return out;
}
} // namespace causal_add
