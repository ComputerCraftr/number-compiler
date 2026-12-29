#ifndef NUMBER_COMPILER_CARTIER_LIE_RING_HPP
#define NUMBER_COMPILER_CARTIER_LIE_RING_HPP

// Alternating multiplication in the fixed Laurent chart of the native wave.
// Coefficients are decimal digits, not coefficients reduced modulo 2.
// This is the exact coupled Cartier section action, not a readout of a row.
#include "paired_boolean_action.hpp"
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <numeric>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace reflected_multiply::cartier {
constexpr std::size_t max_period = 32;
constexpr std::size_t max_states = 64;

// Duplicate an odd primitive ring once to obtain an even reflection chart.
// The doubled section domain is bounded by the primitive spatial motif, not
// by the number of copies in the source or the requested temporal exponent.
struct Sections {
    std::array<std::array<int, max_period>, 2> lane{};
    std::size_t extent = 0; // length of each Cartier section
    static Sections split(std::string_view word) {
        Sections section_value;
        section_value.extent =
            (((word.size() % 2) != 0U) ? word.size() : word.size() / 2);
        for (std::size_t section_index = 0;
             section_index < section_value.extent; ++section_index) {
            section_value.lane[0][section_index] =
                word[(2 * section_index) % word.size()] - '0';
            section_value.lane[1][section_index] =
                word[((2 * section_index) + 1) % word.size()] - '0';
        }
        return section_value;
    }
    std::string join(std::size_t period) const {
        std::string out(period, '0');
        for (std::size_t section_index = 0; section_index < period;
             ++section_index) {
            out[section_index] = static_cast<char>(
                '0' + lane[section_index % 2][section_index / 2]);
        }
        return out;
    }
    // J(P)=t^(2*extent-1)P(t^-1): lane permutation and Laurent reflection.
    Sections reflect() const {
        Sections out;
        out.extent = extent;
        for (std::size_t section_index = 0; section_index < extent;
             ++section_index) {
            out.lane[0][section_index] = lane[1][extent - 1 - section_index];
            out.lane[1][section_index] = lane[0][extent - 1 - section_index];
        }
        return out;
    }
    // Left affine action mP+(t-10)H_m(P). H_m is coefficientwise and
    // commutes with Cartier sectioning. Transport its odd lane to the
    // even lane with a unit Laurent shift; even to odd without a shift.
    template <int M> Sections left() const {
        constexpr int radix_base = 10 / M;
        Sections out;
        out.extent = extent;
        for (std::size_t section_index = 0; section_index < extent;
             ++section_index) {
            const auto prev = (section_index + extent - 1) % extent;
            out.lane[0][section_index] =
                (M * (lane[0][section_index] % radix_base)) +
                (lane[1][prev] / radix_base);
            out.lane[1][section_index] =
                (M * (lane[1][section_index] % radix_base)) +
                (lane[0][section_index] / radix_base);
        }
        return out;
    }
    // R=J L J: the same carry generator, not an independent observer.
    template <int M> Sections right() const {
        return reflect().left<M>().reflect();
    }
    Sections shift() const {
        Sections out;
        out.extent = extent;
        for (std::size_t section_index = 0; section_index < extent;
             ++section_index) {
            out.lane[0][section_index] =
                lane[1][(section_index + extent - 1) % extent];
            out.lane[1][section_index] = lane[0][section_index];
        }
        return out;
    }
};

// In LSD-first raw-wave coordinates the crossed product of the two
// reflected multiplications is t L_m J L_m J. The t is the chart transport
// of one physical two-tick layer. No width trimming inside the padded chart.
// Unlike evaluating a huge affine multiplier m^h, carry normalization is
// performed on the bounded section action before composition.
template <int M> std::string pair_action(std::string_view motif) {
    return Sections::split(motif).right<M>().template left<M>().shift().join(
        motif.size());
}

inline std::string rotate(std::string_view word_view, std::size_t phase) {
    phase %= word_view.size();
    return std::string(word_view.substr(phase)) +
           std::string(word_view.substr(0, phase));
}
struct Point {
    std::string word;
    std::size_t phase;
};
inline Point canonical(std::string_view raw) {
    // Exact primitive period, then least rotation. Offset is a group
    // coordinate outside the semantic ID, not the physical spatial index.
    auto period_length = raw.size();
    for (std::size_t divisor = 1; divisor < period_length; ++divisor) {
        if ((period_length % divisor) != 0U) {
            continue;
        }
        bool good = true;
        for (std::size_t section_index = divisor;
             section_index < period_length && good; ++section_index) {
            good = raw[section_index] == raw[section_index % divisor];
        }
        if (good) {
            period_length = divisor;
            break;
        }
    }
    raw = raw.substr(0, period_length);
    std::string best(raw);
    std::size_t rotation_index = 0;
    for (std::size_t section_index = 1; section_index < period_length;
         ++section_index) {
        auto upper_value = rotate(raw, section_index);
        if (upper_value < best) {
            best = std::move(upper_value);
            rotation_index = section_index;
        }
    }
    return {std::move(best), (period_length - rotation_index) % period_length};
}

// Closed quotient of the alternating operator by cyclic translations.
// L_m L_(10/m)=t and R_m R_(10/m)=t^-1 on a ring. Thus L, R and
// tLR are bijections, preserve primitive period and commute with shifts.
// A repeat in the canonical graph must therefore be the entry state.
// The cap limits distinct semantic states; it is independent of the query
// exponent. No action is issued on a partial graph or at cap exhaustion.
struct DyadicPosition {
    std::size_t depth;
    std::size_t phase;
};
struct ClosureWork {
    std::uint64_t &states;
    std::uint64_t &cells;
};
struct Cycle {
    std::vector<Point> states; // canonical state and rotation from entry
    std::size_t delta = 0;
    // Current correlated ports on canonical source states; no temporal tape.
    std::vector<std::vector<std::uint16_t>> ports;
    template <int M>
    paired::Joint joint(std::size_t pairs, std::size_t phase) const {
        const auto period_length = states.front().word.size();
        const auto cycle_size = states.size();
        const auto rotation_index = pairs % cycle_size;
        const auto &section_value = states[rotation_index];
        const auto section_index =
            ((phase % period_length) + section_value.phase +
             (((pairs / cycle_size) % period_length) * delta)) %
            period_length;
        const auto code = ports[rotation_index][section_index];
        constexpr auto port_count = paired::Bank<M>::dimension;
        return paired::Bank<M>::joint(section_value.word[section_index] - '0',
                                      code / port_count, code % port_count);
    }
    // Enumerate distinct pointed semantic classes, never the requested time.
    // For an authenticated concrete cycle, possible and unavoidable agree.
    template <int M, class Guard>
    std::optional<std::size_t> first_failure(std::size_t phase,
                                             Guard allowed) const {
        for (std::size_t section_index = 0; section_index < order();
             ++section_index) {
            if (!allowed(joint<M>(section_index, phase))) {
                return section_index + 1;
            }
        }
        return std::nullopt;
    }
    std::size_t order() const {
        const auto period_length = states.front().word.size();
        return states.size() * (period_length / std::gcd(period_length, delta));
    }
    Point power(std::size_t pairs, std::size_t phase) const {
        const auto period_length = states.front().word.size();
        const auto cycle_size = states.size();
        const auto &section_value = states[pairs % cycle_size];
        return {
            section_value.word,
            (phase + section_value.phase +
             (((pairs / cycle_size) % period_length) * delta)) %
                period_length,
        };
    }
    int digit(std::size_t pairs, std::size_t phase) const {
        const auto period_length = states.front().word.size();
        const auto cycle_size = states.size();
        const auto &section_value = states[pairs % cycle_size];
        return section_value
                   .word[(phase + section_value.phase +
                          (((pairs / cycle_size) % period_length) * delta)) %
                         period_length] -
               '0';
    }
    // Only for a caller with a symbolic dyadic exponent. No materialized
    // exponent, occurrence rank or fuel is placed in a semantic identity.
    Point dyadic(DyadicPosition position) const {
        auto [depth, phase] = position;
        const auto mod = states.size() * states.front().word.size();
        std::size_t power_value = 2 % mod;
        std::size_t accumulator = 1 % mod;
        while (depth != 0U) {
            if ((depth % 2) != 0U) {
                accumulator = accumulator * power_value % mod;
            }
            power_value = power_value * power_value % mod;
            depth /= 2;
        }
        return power(accumulator, phase);
    }
};

template <int M>
std::optional<Cycle> close(std::string_view word, ClosureWork work) {
    auto &[states, cells] = work;
    Cycle result;
    if (word.empty() || word.size() > max_period) {
        return std::nullopt;
    }
    auto start = canonical(word);
    if (start.word != word || start.phase != 0) {
        return std::nullopt;
    }
    Point current{std::string(word), 0};
    for (;;) {
        if (result.states.size() == max_states) {
            return std::nullopt;
        }
        const auto period_length = current.word.size();
        auto response = paired::cyclic<M>(current.word);
        auto target = canonical(response.next);
        ++states;
        cells += period_length;
        // Verify the period invariant as a guard on the executable law.
        if (target.word.size() != period_length) {
            return std::nullopt;
        }
        const auto phase = (current.phase + target.phase) % period_length;
        result.states.push_back(std::move(current));
        result.ports.push_back(std::move(response.ports));
        if (target.word == word) {
            result.delta = phase;
            return result;
        }
        for (const auto &candidate : result.states) {
            if (candidate.word == target.word) {
                return std::nullopt;
            }
        }
        current = {std::move(target.word), phase};
    }
}
} // namespace reflected_multiply::cartier
#endif
