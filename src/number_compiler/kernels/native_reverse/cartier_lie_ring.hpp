#ifndef NUMBER_COMPILER_CARTIER_LIE_RING_HPP
#define NUMBER_COMPILER_CARTIER_LIE_RING_HPP

// Alternating multiplication in the fixed Laurent chart of the native wave.
// Coefficients are decimal digits, not coefficients reduced modulo 2.
// This is the exact coupled Cartier section action, not a readout of a row.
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

namespace rev10::cartier {
constexpr std::size_t max_period = 32;
constexpr std::size_t max_states = 64;

// Duplicate an odd primitive ring once to obtain an even reflection chart.
// The doubled section domain is bounded by the primitive spatial motif, not
// by the number of copies in the source or the requested temporal exponent.
struct Sections {
    std::array<std::array<int, max_period>, 2> lane{};
    std::size_t extent = 0; // length of each Cartier section
    static Sections split(std::string_view word) {
        Sections sections;
        sections.extent =
            (word.size() % 2 != 0 ? word.size() : word.size() / 2);
        for (std::size_t index = 0; index < sections.extent; ++index) {
            sections.lane[0][index] = word[(2 * index) % word.size()] - '0';
            sections.lane[1][index] =
                word[((2 * index) + 1) % word.size()] - '0';
        }
        return sections;
    }
    std::string join(std::size_t period) const {
        std::string out(period, '0');
        for (std::size_t index = 0; index < period; ++index) {
            out[index] = static_cast<char>('0' + lane[index % 2][index / 2]);
        }
        return out;
    }
    // J(P)=t^(2*extent-1)P(t^-1): lane permutation and Laurent reflection.
    Sections reflect() const {
        Sections out;
        out.extent = extent;
        for (std::size_t index = 0; index < extent; ++index) {
            out.lane[0][index] = lane[1][extent - 1 - index];
            out.lane[1][index] = lane[0][extent - 1 - index];
        }
        return out;
    }
    // Left affine action mP+(t-10)H_m(P). H_m is coefficientwise and
    // commutes with Cartier sectioning. Transport its odd lane to the
    // even lane with a unit Laurent shift; even to odd without a shift.
    template <int M> Sections left() const {
        constexpr int quotient = 10 / M;
        Sections out;
        out.extent = extent;
        for (std::size_t index = 0; index < extent; ++index) {
            const auto prev = (index + extent - 1) % extent;
            out.lane[0][index] =
                (M * (lane[0][index] % quotient)) + (lane[1][prev] / quotient);
            out.lane[1][index] =
                (M * (lane[1][index] % quotient)) + (lane[0][index] / quotient);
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
        for (std::size_t index = 0; index < extent; ++index) {
            out.lane[0][index] = lane[1][(index + extent - 1) % extent];
            out.lane[1][index] = lane[0][index];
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

inline std::string rotate(std::string_view word, std::size_t phase) {
    phase %= word.size();
    return std::string(word.substr(phase)) + std::string(word.substr(0, phase));
}
struct Point {
    std::string word;
    std::size_t phase;
};
inline Point canonical(std::string_view raw) {
    // Exact primitive period, then least rotation. Offset is a group
    // coordinate outside the semantic ID, not the physical spatial index.
    auto period = raw.size();
    for (std::size_t divisor = 1; divisor < period; ++divisor) {
        if (period % divisor != 0) {
            continue;
        }
        bool good = true;
        for (std::size_t index = divisor; index < period && good; ++index) {
            good = raw[index] == raw[index % divisor];
        }
        if (good) {
            period = divisor;
            break;
        }
    }
    raw = raw.substr(0, period);
    std::string best(raw);
    std::size_t rotation = 0;
    for (std::size_t index = 1; index < period; ++index) {
        auto candidate = rotate(raw, index);
        if (candidate < best) {
            best = std::move(candidate);
            rotation = index;
        }
    }
    return {std::move(best), (period - rotation) % period};
}

// Closed quotient of the alternating operator by cyclic translations.
// L_m L_(10/m)=t and R_m R_(10/m)=t^-1 on a ring. Thus L, R and
// tLR are bijections, preserve primitive period and commute with shifts.
// A repeat in the canonical graph must therefore be the entry state.
// The cap limits distinct semantic states; it is independent of the query
// exponent. No action is issued on a partial graph or at cap exhaustion.
struct Cycle {
    std::vector<Point> states; // canonical state and rotation from entry
    std::size_t delta = 0;
    std::size_t order() const {
        const auto period = states.front().word.size();
        return states.size() * (period / std::gcd(period, delta));
    }
    Point power(std::size_t pairs, std::size_t phase) const {
        const auto period = states.front().word.size();
        const auto cycle_size = states.size();
        const auto &point = states[pairs % cycle_size];
        return {point.word, (phase + point.phase +
                             (((pairs / cycle_size) % period) * delta)) %
                                period};
    }
    int digit(std::size_t pairs, std::size_t phase) const {
        const auto period = states.front().word.size(),
                   cycle_size = states.size();
        const auto &point = states[pairs % cycle_size];
        return point.word[(phase + point.phase +
                           (((pairs / cycle_size) % period) * delta)) %
                          period] -
               '0';
    }
    // Only for a caller with a symbolic dyadic exponent. No materialized
    // exponent, occurrence rank or fuel is placed in a semantic identity.
    Point dyadic(std::size_t depth, std::size_t phase) const {
        const auto mod = states.size() * states.front().word.size();
        std::size_t base_power = 2 % mod, residue = 1 % mod;
        while (depth != 0) {
            if ((depth & 1U) != 0) {
                residue = residue * base_power % mod;
            }
            base_power = base_power * base_power % mod;
            depth >>= 1U;
        }
        return power(residue, phase);
    }
};

template <int M>
std::optional<Cycle> close(std::string_view word, std::uint64_t &states,
                           std::uint64_t &cells) {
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
        const auto period = current.word.size();
        auto target = canonical(pair_action<M>(current.word));
        ++states;
        cells += period;
        // Verify the period invariant as a guard on the executable law.
        if (target.word.size() != period) {
            return std::nullopt;
        }
        const auto phase = (current.phase + target.phase) % period;
        result.states.push_back(std::move(current));
        if (target.word == word) {
            result.delta = phase;
            return result;
        }
        for (const auto &visited : result.states) {
            if (visited.word == target.word) {
                return std::nullopt;
            }
        }
        current = {std::move(target.word), phase};
    }
}
} // namespace rev10::cartier
#endif
