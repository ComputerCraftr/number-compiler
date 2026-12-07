// Independent mixed-radix gate oracle for the dense native bitplanes.
#include "dense_digitplanes.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <random>
#include <set>
#include <stdexcept>

using Word = std::uint64_t;
using Digits = std::array<Word, 10>;
using State = rev10::dense::State;

template <int M, int K> Digits direct_gate(const State &state) {
    constexpr int radix = 10 / M;
    std::array<Word, 5> input{}, first_split{}, middle_carries{},
        second_split{};
    Digits middle{}, output{};
    input[K] = ~Word{0};
    for (int digit_index = 0; digit_index < 10; ++digit_index) {
        const auto slot = static_cast<std::size_t>(digit_index);
        const Word selected = state.r[slot / M] & input[slot % M];
        first_split[slot % radix] |= selected;
    }
    for (int digit_index = 0; digit_index < 10; ++digit_index) {
        const auto slot = static_cast<std::size_t>(digit_index);
        middle[slot] = first_split[slot / M] & state.c[slot % M];
        middle_carries[slot / radix] |= middle[slot];
    }
    for (int digit_index = 0; digit_index < 10; ++digit_index) {
        const auto slot = static_cast<std::size_t>(digit_index);
        const Word selected = state.s[slot / M] & middle_carries[slot % M];
        second_split[slot % radix] |= selected;
    }
    for (int digit_index = 0; digit_index < 10; ++digit_index) {
        const auto slot = static_cast<std::size_t>(digit_index);
        output[slot] = second_split[slot / M] & state.t[slot % M];
    }
    return output;
}

template <int M>
int direct_port(State &state, int value, int count, bool emit) {
    constexpr int radix = 10 / M;
    const auto low = direct_gate<M, 0>(state);
    const auto high = direct_gate<M, 1>(state);
    auto port = [](const Digits &ports) {
        if constexpr (M == 2)
            return ports[5] | ports[6] | ports[7] | ports[8] | ports[9];
        else
            return ports[2] | ports[3] | ports[6] | ports[7];
    };
    Word bias = port(low);
    Word linear = bias ^ port(high);
    const int inlet = M == 2 ? value / 5 : (value / 2) % 2;
    for (int shift = 1; shift < count; shift *= 2) {
        bias ^= linear & (bias << shift);
        linear &= (linear << shift) | ((Word{1} << shift) - 1);
    }
    const Word choice =
        ((bias ^ (inlet != 0 ? linear : 0)) << 1) | static_cast<Word>(inlet);
    Digits source{};
    int output = 0;
    for (int digit_index = 0; digit_index < 10; ++digit_index) {
        const auto slot = static_cast<std::size_t>(digit_index);
        const Word digit = (low[slot] & ~choice) | (high[slot] & choice);
        if (((digit >> (count - 1)) & 1) != 0)
            output = digit_index;
        source[slot] = (digit << 1) | static_cast<Word>(digit_index == value);
    }
    if (!emit)
        return output;

    std::array<Word, 5> q0{}, first_split{}, q1{}, second_split{}, q2{}, q3{};
    Digits middle{};
    for (int digit_index = 0; digit_index < 10; ++digit_index)
        q0[static_cast<std::size_t>(digit_index / radix)] |=
            source[static_cast<std::size_t>(digit_index)];
    for (int digit_index = 0; digit_index < 10; ++digit_index) {
        const auto slot = static_cast<std::size_t>(digit_index);
        const Word selected = state.r[slot / M] & q0[slot % M];
        first_split[slot % radix] |= selected;
        q1[slot / radix] |= selected;
    }
    for (int digit_index = 0; digit_index < 10; ++digit_index) {
        const auto slot = static_cast<std::size_t>(digit_index);
        middle[slot] = first_split[slot / M] & state.c[slot % M];
        q2[slot / radix] |= middle[slot];
    }
    for (int digit_index = 0; digit_index < 10; ++digit_index) {
        const auto slot = static_cast<std::size_t>(digit_index);
        const Word selected = state.s[slot / M] & q2[slot % M];
        second_split[slot % radix] |= selected;
        q3[slot / radix] |= selected;
    }
    state.c = q1;
    state.t = q3;
    state.r = {};
    state.s = {};
    for (int digit_index = 0; digit_index < 10; ++digit_index) {
        const auto slot = static_cast<std::size_t>(digit_index);
        state.r[slot % radix] |= source[slot];
        state.s[slot % radix] |= middle[slot];
    }
    return output;
}

template <int M> void check(State input, int digit, int count) {
    const Word mask = count == 64 ? ~Word{0} : (Word{1} << count) - 1;
    for (const bool emit : {false, true}) {
        for (const bool hardware : {false, rev10::dense::has_pmull()}) {
            State expected = input;
            State actual = input;
            const int reference = direct_port<M>(expected, digit, count, emit);
            const int result = rev10::dense::digitplanes<M>(
                actual, digit, count, emit, hardware);
            if (reference != result)
                throw std::runtime_error("wrong selected digit");
            for (std::size_t i = 0; i < 5; ++i)
                if (((expected.r[i] ^ actual.r[i]) & mask) != 0 ||
                    ((expected.c[i] ^ actual.c[i]) & mask) != 0 ||
                    ((expected.s[i] ^ actual.s[i]) & mask) != 0 ||
                    ((expected.t[i] ^ actual.t[i]) & mask) != 0) {
                    std::cerr
                        << "M=" << M << " digit=" << digit << " count=" << count
                        << " emit=" << emit << " index=" << i
                        << " expected=" << (expected.r[i] & mask) << ","
                        << (expected.c[i] & mask) << ","
                        << (expected.s[i] & mask) << ","
                        << (expected.t[i] & mask)
                        << " actual=" << (actual.r[i] & mask) << ","
                        << (actual.c[i] & mask) << "," << (actual.s[i] & mask)
                        << "," << (actual.t[i] & mask) << "\n";
                    throw std::runtime_error("wrong ordered carry port");
                }
        }
    }
}

template <int M> void validate() {
    constexpr int B = 10 / M;
    std::set<std::array<int, 10>> one_digit_responses;
    std::set<std::array<int, 200>> two_digit_responses;
    for (int r = 0; r < B; ++r)
        for (int c = 0; c < M; ++c)
            for (int s = 0; s < B; ++s)
                for (int t = 0; t < M; ++t)
                    for (int digit = 0; digit < 10; ++digit)
                        for (const int count : {1, 7, 63, 64}) {
                            State input;
                            input.r[static_cast<std::size_t>(r)] = ~Word{0};
                            input.c[static_cast<std::size_t>(c)] = ~Word{0};
                            input.s[static_cast<std::size_t>(s)] = ~Word{0};
                            input.t[static_cast<std::size_t>(t)] = ~Word{0};
                            check<M>(input, digit, count);
                        }
    // A projected first digit has fewer responses than the physical port.
    // Continue each full state through every next digit before quotienting.
    for (int r = 0; r < B; ++r)
        for (int c = 0; c < M; ++c)
            for (int s = 0; s < B; ++s)
                for (int t = 0; t < M; ++t) {
                    State input;
                    input.r[static_cast<std::size_t>(r)] = ~Word{0};
                    input.c[static_cast<std::size_t>(c)] = ~Word{0};
                    input.s[static_cast<std::size_t>(s)] = ~Word{0};
                    input.t[static_cast<std::size_t>(t)] = ~Word{0};
                    std::array<int, 10> first{};
                    std::array<int, 200> pair{};
                    for (int a = 0; a < 10; ++a) {
                        State next = input;
                        first[static_cast<std::size_t>(a)] =
                            rev10::dense::digitplanes<M>(next, a, 1, true,
                                                         false);
                        for (int b = 0; b < 10; ++b) {
                            State later = next;
                            const auto index =
                                static_cast<std::size_t>(20 * a + 2 * b);
                            pair[index] = first[static_cast<std::size_t>(a)];
                            pair[index + 1] = rev10::dense::digitplanes<M>(
                                later, b, 1, true, false);
                        }
                    }
                    one_digit_responses.insert(first);
                    two_digit_responses.insert(pair);
                }
    constexpr std::size_t expected_first = M == 2 ? 30 : 20;
    if (one_digit_responses.size() != expected_first ||
        two_digit_responses.size() != 100)
        throw std::runtime_error("invalid selected-digit response quotient");
    std::mt19937_64 random(2026 + M);
    for (int trial = 0; trial < 3000; ++trial) {
        const int count = 1 + static_cast<int>(random() % 64);
        const int digit = static_cast<int>(random() % 10);
        State input;
        for (int i = 0; i < count; ++i) {
            const Word bit = Word{1} << i;
            input.r[random() % B] |= bit;
            input.c[random() % M] |= bit;
            input.s[random() % B] |= bit;
            input.t[random() % M] |= bit;
        }
        check<M>(input, digit, count);
    }
}

int main() {
    validate<2>();
    validate<5>();
    std::cout << "ordered ports match independent mixed-radix oracle\n";
}
