// Independent mixed-radix gate oracle for the dense native bitplanes.
#include "dense_digitplanes.hpp"

#include <array>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <iostream>
#include <random>
#include <set>
#include <stdexcept>

constexpr int decimal_base = 10;
constexpr int carry_slots = decimal_base / 2;
constexpr int pair_states = decimal_base * decimal_base;
constexpr int lane_count = 64;
constexpr int trials = 3000;
constexpr unsigned test_seed = 2026;
using Word = std::uint64_t;
using Carry = std::array<Word, carry_slots>;
using Digits = std::array<Word, decimal_base>;
using reflected_multiply::dense::State;

template <int M, int K> Digits direct_gate(const State &state) {
    constexpr int radix = decimal_base / M;
    Carry input{};
    Carry first_split{};
    Carry middle_carries{};
    Carry second_split{};
    Digits middle{};
    Digits output{};
    input[K] = ~Word{0};
    for (int digit_index = 0; digit_index < decimal_base; ++digit_index) {
        const auto slot = static_cast<std::size_t>(digit_index);
        const Word selected = state.r[slot / M] & input[slot % M];
        first_split[slot % radix] |= selected;
    }
    for (int digit_index = 0; digit_index < decimal_base; ++digit_index) {
        const auto slot = static_cast<std::size_t>(digit_index);
        middle[slot] = first_split[slot / M] & state.c[slot % M];
        middle_carries[slot / radix] |= middle[slot];
    }
    for (int digit_index = 0; digit_index < decimal_base; ++digit_index) {
        const auto slot = static_cast<std::size_t>(digit_index);
        const Word selected = state.s[slot / M] & middle_carries[slot % M];
        second_split[slot % radix] |= selected;
    }
    for (int digit_index = 0; digit_index < decimal_base; ++digit_index) {
        const auto slot = static_cast<std::size_t>(digit_index);
        output[slot] = second_split[slot / M] & state.t[slot % M];
    }
    return output;
}

struct Selection {
    int value;
    int count;
};
template <int M> int direct_port(State &state, Selection selection, bool emit) {
    const auto [value, count] = selection;
    constexpr int radix = decimal_base / M;
    const auto low = direct_gate<M, 0>(state);
    const auto high = direct_gate<M, 1>(state);
    auto port = [](const Digits &ports) {
        Word combined = 0;
        for (int digit = 0; digit < decimal_base; ++digit) {
            const bool active =
                M == 2 ? digit >= carry_slots : (digit / 2) % 2 != 0;
            if (active) {
                combined |= ports[static_cast<std::size_t>(digit)];
            }
        }
        return combined;
    };
    Word bias = port(low);
    Word linear = bias ^ port(high);
    const int inlet = M == 2 ? value / carry_slots : (value / 2) % 2;
    for (unsigned shift = 1; shift < static_cast<unsigned>(count); shift *= 2) {
        bias ^= linear & (bias << shift);
        linear &= (linear << shift) | ((Word{1} << shift) - 1);
    }
    const Word choice =
        ((bias ^ (inlet != 0 ? linear : 0)) << 1U) | static_cast<Word>(inlet);
    Digits source{};
    int output = 0;
    for (int digit_index = 0; digit_index < decimal_base; ++digit_index) {
        const auto slot = static_cast<std::size_t>(digit_index);
        const Word digit = (low[slot] & ~choice) | (high[slot] & choice);
        if (((digit >> static_cast<unsigned>(count - 1)) & 1U) != 0) {
            output = digit_index;
        }
        source[slot] = (digit << 1U) | static_cast<Word>(digit_index == value);
    }
    if (!emit) {
        return output;
    }

    Carry q0{};
    Carry first_split{};
    Carry q1{};
    Carry second_split{};
    Carry q2{};
    Carry q3{};
    Digits middle{};
    for (int digit_index = 0; digit_index < decimal_base; ++digit_index) {
        q0[static_cast<std::size_t>(digit_index / radix)] |=
            source[static_cast<std::size_t>(digit_index)];
    }
    for (int digit_index = 0; digit_index < decimal_base; ++digit_index) {
        const auto slot = static_cast<std::size_t>(digit_index);
        const Word selected = state.r[slot / M] & q0[slot % M];
        first_split[slot % radix] |= selected;
        q1[slot / radix] |= selected;
    }
    for (int digit_index = 0; digit_index < decimal_base; ++digit_index) {
        const auto slot = static_cast<std::size_t>(digit_index);
        middle[slot] = first_split[slot / M] & state.c[slot % M];
        q2[slot / radix] |= middle[slot];
    }
    for (int digit_index = 0; digit_index < decimal_base; ++digit_index) {
        const auto slot = static_cast<std::size_t>(digit_index);
        const Word selected = state.s[slot / M] & q2[slot % M];
        second_split[slot % radix] |= selected;
        q3[slot / radix] |= selected;
    }
    state.c = q1;
    state.t = q3;
    state.r = {};
    state.s = {};
    for (int digit_index = 0; digit_index < decimal_base; ++digit_index) {
        const auto slot = static_cast<std::size_t>(digit_index);
        state.r[slot % radix] |= source[slot];
        state.s[slot % radix] |= middle[slot];
    }
    return output;
}

template <int M> void check(State input, int digit, int count) {
    const Word mask = count == lane_count
                          ? ~Word{0}
                          : (Word{1} << static_cast<unsigned>(count)) - 1;
    for (const bool emit : {false, true}) {
        for (const bool hardware :
             {false, reflected_multiply::dense::has_pmull()}) {
            State expected = input;
            State actual = input;
            const int reference =
                direct_port<M>(expected, {digit, count}, emit);
            const int result = reflected_multiply::dense::digitplanes<M>(
                {actual, digit, count, emit, hardware});
            if (reference != result) {
                throw std::runtime_error("wrong selected digit");
            }
            for (std::size_t index = 0; index < carry_slots; ++index) {
                if (((expected.r[index] ^ actual.r[index]) & mask) != 0 ||
                    ((expected.c[index] ^ actual.c[index]) & mask) != 0 ||
                    ((expected.s[index] ^ actual.s[index]) & mask) != 0 ||
                    ((expected.t[index] ^ actual.t[index]) & mask) != 0) {
                    std::cerr
                        << "M=" << M << " digit=" << digit << " count=" << count
                        << " emit=" << emit << " index=" << index
                        << " expected=" << (expected.r[index] & mask) << ","
                        << (expected.c[index] & mask) << ","
                        << (expected.s[index] & mask) << ","
                        << (expected.t[index] & mask)
                        << " actual=" << (actual.r[index] & mask) << ","
                        << (actual.c[index] & mask) << ","
                        << (actual.s[index] & mask) << ","
                        << (actual.t[index] & mask) << "\n";
                    throw std::runtime_error("wrong ordered carry port");
                }
            }
        }
    }
}

using Response = std::array<int, decimal_base>;
using PairResponse = std::array<int, std::size_t{2} * pair_states>;

template <int M>
void record_responses(const State &input,
                      std::set<Response> &one_digit_responses,
                      std::set<PairResponse> &two_digit_responses) {
    Response first{};
    PairResponse pair{};
    for (int first_digit = 0; first_digit < decimal_base; ++first_digit) {
        State next = input;
        first[static_cast<std::size_t>(first_digit)] =
            reflected_multiply::dense::digitplanes<M>(
                {next, first_digit, 1, true, false});
        for (int second_digit = 0; second_digit < decimal_base;
             ++second_digit) {
            State later = next;
            const auto index = ((std::size_t{2} * decimal_base) *
                                static_cast<std::size_t>(first_digit)) +
                               (2U * static_cast<std::size_t>(second_digit));
            pair[index] = first[static_cast<std::size_t>(first_digit)];
            pair[index + 1] = reflected_multiply::dense::digitplanes<M>(
                {later, second_digit, 1, true, false});
        }
    }
    one_digit_responses.insert(first);
    two_digit_responses.insert(pair);
}

template <int M> void validate(unsigned seed) {
    constexpr int radix = decimal_base / M;
    std::set<Response> one_digit_responses;
    std::set<PairResponse> two_digit_responses;
    // Decode all four port coordinates in the original nested-loop order.
    for (int code = 0; code < pair_states; ++code) {
        int remaining = code;
        State input;
        input.t[static_cast<std::size_t>(remaining % M)] = ~Word{0};
        remaining /= M;
        input.s[static_cast<std::size_t>(remaining % radix)] = ~Word{0};
        remaining /= radix;
        input.c[static_cast<std::size_t>(remaining % M)] = ~Word{0};
        input.r[static_cast<std::size_t>(remaining / M)] = ~Word{0};
        for (int digit = 0; digit < decimal_base; ++digit) {
            for (const int count : {1, 7, 63, 64}) {
                check<M>(input, digit, count);
            }
        }
        record_responses<M>(input, one_digit_responses, two_digit_responses);
    }
    constexpr std::size_t expected_first = M == 2 ? 30 : 20;
    if (one_digit_responses.size() != expected_first ||
        two_digit_responses.size() != pair_states) {
        throw std::runtime_error("invalid selected-digit response quotient");
    }
    std::mt19937_64 random(seed + static_cast<unsigned>(M));
    for (int trial = 0; trial < trials; ++trial) {
        const int count = 1 + static_cast<int>(random() % lane_count);
        const int digit = static_cast<int>(random() % decimal_base);
        State input;
        for (int bit_index = 0; bit_index < count; ++bit_index) {
            const Word bit = Word{1} << static_cast<unsigned>(bit_index);
            input.r[random() % radix] |= bit;
            input.c[random() % M] |= bit;
            input.s[random() % radix] |= bit;
            input.t[random() % M] |= bit;
        }
        check<M>(input, digit, count);
    }
}

int main() try {
    validate<2>(test_seed);
    validate<carry_slots>(test_seed);
    std::cout << "ordered ports match independent mixed-radix oracle\n";
} catch (const std::exception &error) {
    std::cerr << error.what() << '\n';
    return 1;
} catch (...) {
    std::cerr << "unexpected exception in ordered port controls\n";
    return 1;
}
