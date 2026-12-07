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
        Sections s;
        s.extent = (word.size() % 2 != 0 ? word.size() : word.size() / 2);
        for (std::size_t i = 0; i < s.extent; ++i) {
            s.lane[0][i] = word[(2 * i) % word.size()] - '0';
            s.lane[1][i] = word[((2 * i) + 1) % word.size()] - '0';
        }
        return s;
    }
    std::string join(std::size_t period) const {
        std::string out(period, '0');
        for (std::size_t i = 0; i < period; ++i) {
            out[i] = static_cast<char>('0' + lane[i % 2][i / 2]);
        }
        return out;
    }
    // J(P)=t^(2*extent-1)P(t^-1): lane permutation and Laurent reflection.
    Sections reflect() const {
        Sections out;
        out.extent = extent;
        for (std::size_t i = 0; i < extent; ++i) {
            out.lane[0][i] = lane[1][extent - 1 - i];
            out.lane[1][i] = lane[0][extent - 1 - i];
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
        for (std::size_t i = 0; i < extent; ++i) {
            const auto prev = (i + extent - 1) % extent;
            out.lane[0][i] =
                (M * (lane[0][i] % quotient)) + (lane[1][prev] / quotient);
            out.lane[1][i] =
                (M * (lane[1][i] % quotient)) + (lane[0][i] / quotient);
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
        for (std::size_t i = 0; i < extent; ++i) {
            out.lane[0][i] = lane[1][(i + extent - 1) % extent];
            out.lane[1][i] = lane[0][i];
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

inline std::string rotate(std::string_view w, std::size_t phase) {
    phase %= w.size();
    return std::string(w.substr(phase)) + std::string(w.substr(0, phase));
}
struct Point {
    std::string word;
    std::size_t phase;
};
inline Point canonical(std::string_view raw) {
    // Exact primitive period, then least rotation. Offset is a group
    // coordinate outside the semantic ID, not the physical spatial index.
    auto p = raw.size();
    for (std::size_t d = 1; d < p; ++d) {
        if (p % d != 0) {
            continue;
        }
        bool good = true;
        for (std::size_t i = d; i < p && good; ++i) {
            good = raw[i] == raw[i % d];
        }
        if (good) {
            p = d;
            break;
        }
    }
    raw = raw.substr(0, p);
    std::string best(raw);
    std::size_t k = 0;
    for (std::size_t i = 1; i < p; ++i) {
        auto v = rotate(raw, i);
        if (v < best) {
            best = std::move(v);
            k = i;
        }
    }
    return {std::move(best), (p - k) % p};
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
        const auto p = states.front().word.size();
        return states.size() * (p / std::gcd(p, delta));
    }
    Point power(std::size_t pairs, std::size_t phase) const {
        const auto p = states.front().word.size();
        const auto c = states.size();
        const auto &s = states[pairs % c];
        return {s.word, (phase + s.phase + (((pairs / c) % p) * delta)) % p};
    }
    int digit(std::size_t pairs, std::size_t phase) const {
        const auto p = states.front().word.size(), c = states.size();
        const auto &s = states[pairs % c];
        return s.word[(phase + s.phase + (((pairs / c) % p) * delta)) % p] -
               '0';
    }
    // Only for a caller with a symbolic dyadic exponent. No materialized
    // exponent, occurrence rank or fuel is placed in a semantic identity.
    Point dyadic(std::size_t depth, std::size_t phase) const {
        const auto mod = states.size() * states.front().word.size();
        std::size_t x = 2 % mod, r = 1 % mod;
        while (depth != 0) {
            if ((depth & 1U) != 0) {
                r = r * x % mod;
            }
            x = x * x % mod;
            depth >>= 1U;
        }
        return power(r, phase);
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
        const auto p = current.word.size();
        auto target = canonical(pair_action<M>(current.word));
        ++states;
        cells += p;
        // Verify the period invariant as a guard on the executable law.
        if (target.word.size() != p) {
            return std::nullopt;
        }
        const auto phase = (current.phase + target.phase) % p;
        result.states.push_back(std::move(current));
        if (target.word == word) {
            result.delta = phase;
            return result;
        }
        for (const auto &q : result.states) {
            if (q.word == target.word) {
                return std::nullopt;
            }
        }
        current = {std::move(target.word), phase};
    }
}
} // namespace rev10::cartier
#endif
