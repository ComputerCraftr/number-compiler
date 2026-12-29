#ifndef NUMBER_COMPILER_PAIRED_BOOLEAN_ACTION_HPP
#define NUMBER_COMPILER_PAIRED_BOOLEAN_ACTION_HPP

// Paired multiplication on correlated carry ports. Boolean OR is choice,
// not path multiplicity. An unmarked matrix ID is NOT an output-action ID.
#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace reflected_multiply::paired {
using Word = std::uint32_t;
constexpr int decimal_alphabet = 10;
constexpr int quinary = 5;
constexpr std::size_t double_states = 7;
constexpr std::size_t five_states = 11;
struct HitTimes {
    std::uint64_t lo;
    std::uint64_t hi;
};
template <std::size_t Dimension> struct Matrix {
    static_assert(Dimension > 0 &&
                  Dimension <= std::numeric_limits<Word>::digits);
    std::array<Word, Dimension> rows{};
    constexpr bool operator==(const Matrix &) const = default;
    constexpr bool has(std::size_t inlet, std::size_t outlet) const {
        return (rows[inlet] & (Word{1} << outlet)) != 0;
    }
    constexpr void set(std::size_t inlet, std::size_t outlet) {
        rows[inlet] |= Word{1} << outlet;
    }
    static constexpr Matrix identity() {
        Matrix result;
        for (std::size_t inlet = 0; inlet < Dimension; ++inlet) {
            result.set(inlet, inlet);
        }
        return result;
    }
    constexpr Matrix operator|(const Matrix &other) const {
        Matrix result;
        for (std::size_t inlet = 0; inlet < Dimension; ++inlet) {
            result.rows[inlet] = rows[inlet] | other.rows[inlet];
        }
        return result;
    }
    constexpr Matrix operator&(const Matrix &other) const {
        Matrix result;
        for (std::size_t inlet = 0; inlet < Dimension; ++inlet) {
            result.rows[inlet] = rows[inlet] & other.rows[inlet];
        }
        return result;
    }
    constexpr Matrix transpose() const {
        Matrix result;
        for (std::size_t inlet = 0; inlet < Dimension; ++inlet) {
            auto live = rows[inlet];
            while (live) {
                result.set(static_cast<std::size_t>(std::countr_zero(live)),
                           inlet);
                live &= live - 1;
            }
        }
        return result;
    }
    constexpr Matrix operator*(const Matrix &other) const {
        Matrix result;
        for (std::size_t inlet = 0; inlet < Dimension; ++inlet) {
            auto live = rows[inlet];
            while (live) {
                result.rows[inlet] |=
                    other
                        .rows[static_cast<std::size_t>(std::countr_zero(live))];
                live &= live - 1;
            }
        }
        return result;
    }
};

// Safe and broken can overlap, even with identical endpoint classes.
template <std::size_t Dimension> struct Guarded {
    Matrix<Dimension> all, safe, broken;
    static constexpr Guarded identity() {
        return {
            Matrix<Dimension>::identity(),
            Matrix<Dimension>::identity(),
            {},
        };
    }
    constexpr Guarded operator*(const Guarded &other) const {
        return {
            all * other.all,
            safe * other.safe,
            (broken * other.all) | (safe * other.broken),
        };
    }
};

// Min/max FIRST failure on complete compatible paths. Time is a readout,
// never a semantic key. Zero means no failing path. Machine-duration
// receiver; closed cyclic actions additionally support dyadic readouts.
template <std::size_t Dimension> struct FirstHit {
    Guarded<Dimension> relation = Guarded<Dimension>::identity();
    std::uint64_t duration = 0;
    std::array<std::array<std::uint64_t, Dimension>, Dimension> earliest{},
        latest{};
    static FirstHit leaf(const Guarded<Dimension> &result) {
        FirstHit action;
        action.relation = result;
        action.duration = 1;
        for (std::size_t inlet = 0; inlet < Dimension; ++inlet) {
            for (std::size_t outlet = 0; outlet < Dimension; ++outlet) {
                if (result.broken.has(inlet, outlet)) {
                    action.earliest[inlet][outlet] =
                        action.latest[inlet][outlet] = 1;
                }
            }
        }
        return action;
    }
    FirstHit operator*(const FirstHit &other) const {
        if (other.duration >
            std::numeric_limits<std::uint64_t>::max() - duration) {
            throw std::overflow_error("paired first-hit duration overflow");
        }
        FirstHit combined;
        combined.relation = relation * other.relation;
        combined.duration = duration + other.duration;
        auto add = [&](std::size_t inlet, std::size_t outlet, HitTimes times) {
            const auto [lo, hi] = times;
            auto &earliest_value = combined.earliest[inlet][outlet];
            earliest_value = earliest_value ? std::min(earliest_value, lo) : lo;
            combined.latest[inlet][outlet] =
                std::max(combined.latest[inlet][outlet], hi);
        };
        for (std::size_t inlet = 0; inlet < Dimension; ++inlet) {
            for (std::size_t middle = 0; middle < Dimension; ++middle) {
                for (std::size_t outlet = 0; outlet < Dimension; ++outlet) {
                    if (earliest[inlet][middle] &&
                        other.relation.all.has(middle, outlet)) {
                        add(inlet, outlet,
                            {earliest[inlet][middle], latest[inlet][middle]});
                    }
                    if (relation.safe.has(inlet, middle) &&
                        other.earliest[middle][outlet]) {
                        add(inlet, outlet,
                            {
                                duration + other.earliest[middle][outlet],
                                duration + other.latest[middle][outlet],
                            });
                    }
                }
            }
        }
        return combined;
    }
    FirstHit power(std::uint64_t count) const {
        FirstHit result;
        FirstHit base = *this;
        while (count != 0U) {
            if ((count & std::uint64_t{1}) != 0U) {
                result = result * base;
            }
            count >>= 1U;
            if (count != 0U) {
                base = base * base;
            }
        }
        return result;
    }
    struct Answer {
        bool admitted = false, survives = false;
        std::uint64_t possible = 0, unavoidable = 0;
    };
    Answer read(const Matrix<Dimension> &context) const {
        Answer out;
        std::uint64_t last = 0;
        for (std::size_t inlet = 0; inlet < Dimension; ++inlet) {
            for (std::size_t outlet = 0; outlet < Dimension; ++outlet) {
                if (context.has(inlet, outlet) &&
                    relation.all.has(inlet, outlet)) {
                    out.admitted = true;
                    out.survives |= relation.safe.has(inlet, outlet);
                    if (const auto hit_time = earliest[inlet][outlet];
                        hit_time) {
                        out.possible = out.possible
                                           ? std::min(out.possible, hit_time)
                                           : hit_time;
                        last = std::max(last, latest[inlet][outlet]);
                    }
                }
            }
        }
        if (out.admitted && !out.survives) {
            out.unavoidable = last;
        }
        return out;
    }
};

struct Joint {
    int digit, left, right, emitted;
    bool operator==(const Joint &) const = default;
};
template <int M> struct Bank {
    static_assert(M == 2 || M == quinary);
    static constexpr std::size_t dimension =
        static_cast<std::size_t>(M) * static_cast<std::size_t>(M);
    static constexpr std::size_t capacity =
        M == 2 ? double_states : five_states;
    using Mat = Matrix<dimension>;
    using Id = std::uint8_t;
    static constexpr int value(int digit_value, int inlet, int outlet) {
        return (M * M * digit_value) + (M * (outlet % M)) + (inlet / M);
    }
    static constexpr Joint joint(int digit_value, int inlet, int outlet) {
        return {
            digit_value,
            inlet,
            outlet,
            value(digit_value, inlet, outlet) % decimal_alphabet,
        };
    }
    static constexpr std::size_t label(Joint item) {
        return (((static_cast<std::size_t>(item.digit) * dimension) +
                 static_cast<std::size_t>(item.left)) *
                dimension) +
               static_cast<std::size_t>(item.right);
    }
    static constexpr Mat digit(int digit_value) {
        Mat result;
        for (int inlet = 0; inlet < int(dimension); ++inlet) {
            for (int outlet = 0; outlet < int(dimension); ++outlet) {
                if (value(digit_value, inlet, outlet) / decimal_alphabet ==
                    (M * (inlet % M)) + (outlet / M)) {
                    result.set(static_cast<std::size_t>(inlet),
                               static_cast<std::size_t>(outlet));
                }
            }
        }
        return result;
    }
    std::array<Mat, capacity> matrices{};
    std::array<Id, decimal_alphabet> letters{};
    std::array<std::array<Id, capacity>, capacity> product{};
    std::size_t size = 0;
    constexpr Id intern(const Mat &result) {
        for (std::size_t index = 0; index < size; ++index) {
            if (matrices[index] == result) {
                return static_cast<Id>(index);
            }
        }
        if (size == capacity) {
            throw std::logic_error("paired Boolean monoid not closed");
        }
        matrices[size] = result;
        return static_cast<Id>(size++);
    }
    constexpr Bank() {
        intern(Mat::identity());
        for (int digit_value = 0; digit_value < decimal_alphabet;
             ++digit_value) {
            letters[static_cast<std::size_t>(digit_value)] =
                intern(digit(digit_value));
        }
        for (std::size_t index = 0; index < size; ++index) {
            for (std::size_t item = 0; item < size; ++item) {
                product[index][item] = intern(matrices[index] * matrices[item]);
            }
        }
    }
    // A bit in the returned matrix denotes one COMPLETE local joint label
    // (source digit, left port, right port, emitted digit). For a general
    // receiving relation C, pull it back as prefix^T C suffix^T.
    constexpr Mat support(int digit_value, const Mat &context) const {
        return matrices[letters[static_cast<std::size_t>(digit_value)]] &
               context;
    }
    template <class Guard>
    static Guarded<dimension> marked(int digit_value, Guard allowed) {
        Guarded<dimension> guarded;
        guarded.all = digit(digit_value);
        for (int inlet = 0; inlet < int(dimension); ++inlet) {
            for (int outlet = 0; outlet < int(dimension); ++outlet) {
                if (guarded.all.has(static_cast<std::size_t>(inlet),
                                    static_cast<std::size_t>(outlet))) {
                    (allowed(joint(digit_value, inlet, outlet))
                         ? guarded.safe
                         : guarded.broken)
                        .set(static_cast<std::size_t>(inlet),
                             static_cast<std::size_t>(outlet));
                }
            }
        }
        return guarded;
    }
};
template <int M> inline constexpr Bank<M> bank{};
static_assert(bank<2>.size == double_states &&
              bank<quinary>.size == five_states);

// Contract a marked edge against the receiving context of the SAME whole
// cyclic path. Construct the successor from the unique joint marks.
struct Step {
    std::string next;
    std::vector<std::uint16_t> ports;
};
template <int M> Step cyclic(std::string_view word) {
    const auto width = word.size();
    if (!width) {
        throw std::invalid_argument("empty paired source");
    }
    const auto &action = bank<M>;
    constexpr auto port_count = Bank<M>::dimension;
    std::vector<typename Bank<M>::Id> prefix(width + 1);
    std::vector<typename Bank<M>::Id> suffix(width + 1);
    for (std::size_t index = 0; index < width; ++index) {
        const int digit_value = word[index] - '0';
        if (digit_value < 0 || digit_value >= decimal_alphabet) {
            throw std::invalid_argument("invalid paired source digit");
        }
        prefix[index + 1] =
            action
                .product[prefix[index]]
                        [action.letters[static_cast<std::size_t>(digit_value)]];
    }
    for (std::size_t index = width; index > 0; --index) {
        suffix[index - 1] =
            action.product[action.letters[static_cast<std::size_t>(
                word[index - 1] - '0')]][suffix[index]];
    }
    Step out{std::string(width, '0'), std::vector<std::uint16_t>(width)};
    for (std::size_t index = 0; index < width; ++index) {
        const int digit_value = word[index] - '0';
        const auto &context =
            action.matrices[action.product[suffix[index + 1]][prefix[index]]];
        const auto support = action.support(digit_value, context.transpose());
        bool seen = false;
        for (std::size_t inlet = 0; inlet < port_count; ++inlet) {
            auto live = support.rows[inlet];
            while (live) {
                const auto outlet =
                    static_cast<std::size_t>(std::countr_zero(live));
                live &= live - 1;
                if (seen) {
                    throw std::logic_error("nonunique cyclic paired support");
                }
                seen = true;
                const auto item =
                    Bank<M>::joint(digit_value, static_cast<int>(inlet),
                                   static_cast<int>(outlet));
                out.ports[index] =
                    static_cast<std::uint16_t>((inlet * port_count) + outlet);
                out.next[(index + 1) % width] =
                    static_cast<char>('0' + item.emitted);
            }
        }
        if (!seen) {
            throw std::logic_error("empty cyclic paired support");
        }
    }
    return out;
}
} // namespace reflected_multiply::paired
#endif
