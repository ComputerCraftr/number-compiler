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

using Word = std::uint64_t;
using Digits = std::array<Word, 10>;
using reflected_multiply::dense::State;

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
        if constexpr (M == 2) {
            return ports[5] | ports[6] | ports[7] | ports[8] | ports[9];
        } else {
            return ports[2] | ports[3] | ports[6] | ports[7];
        }
    };
    Word bias = port(low);
    Word linear = bias ^ port(high);
    const int inlet = M == 2 ? value / 5 : (value / 2) % 2;
    for (unsigned shift = 1; shift < static_cast<unsigned>(count); shift *= 2) {
        bias ^= linear & (bias << shift);
        linear &= (linear << shift) | ((Word{1} << shift) - 1);
    }
    const Word choice =
        ((bias ^ (inlet != 0 ? linear : 0)) << 1U) | static_cast<Word>(inlet);
    Digits source{};
    int output = 0;
    for (int digit_index = 0; digit_index < 10; ++digit_index) {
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

    std::array<Word, 5> q0{}, first_split{}, q1{}, second_split{}, q2{}, q3{};
    Digits middle{};
    for (int digit_index = 0; digit_index < 10; ++digit_index) {
        q0[static_cast<std::size_t>(digit_index / radix)] |=
            source[static_cast<std::size_t>(digit_index)];
    }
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
    const Word mask =
        count == 64 ? ~Word{0} : (Word{1} << static_cast<unsigned>(count)) - 1;
    for (const bool emit : {false, true}) {
        for (const bool hardware :
             {false, reflected_multiply::dense::has_pmull()}) {
            State expected = input;
            State actual = input;
            const int reference = direct_port<M>(expected, digit, count, emit);
            const int result = reflected_multiply::dense::digitplanes<M>(
                {actual, digit, count, emit, hardware});
            if (reference != result) {
                throw std::runtime_error("wrong selected digit");
            }
            for (std::size_t index = 0; index < 5; ++index) {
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

template <int M> void validate(unsigned seed) {
    constexpr int radix = 10 / M;
    std::set<std::array<int, 10>> one_digit_responses;
    std::set<std::array<int, 200>> two_digit_responses;
    for (int first_row = 0; first_row < radix; ++first_row) {
        for (int first_carry = 0; first_carry < M; ++first_carry) {
            for (int second_row = 0; second_row < radix; ++second_row) {
                for (int second_carry = 0; second_carry < M; ++second_carry) {
                    for (int digit = 0; digit < 10; ++digit) {
                        for (const int count : {1, 7, 63, 64}) {
                            State input;
                            input.r[static_cast<std::size_t>(first_row)] =
                                ~Word{0};
                            input.c[static_cast<std::size_t>(first_carry)] =
                                ~Word{0};
                            input.s[static_cast<std::size_t>(second_row)] =
                                ~Word{0};
                            input.t[static_cast<std::size_t>(second_carry)] =
                                ~Word{0};
                            check<M>(input, digit, count);
                        }
                    }
                }
            }
        }
    }
    // A projected first digit has fewer responses than the physical port.
    // Continue each full state through every next digit before quotienting.
    for (int first_row = 0; first_row < radix; ++first_row) {
        for (int first_carry = 0; first_carry < M; ++first_carry) {
            for (int second_row = 0; second_row < radix; ++second_row) {
                for (int second_carry = 0; second_carry < M; ++second_carry) {
                    State input;
                    input.r[static_cast<std::size_t>(first_row)] = ~Word{0};
                    input.c[static_cast<std::size_t>(first_carry)] = ~Word{0};
                    input.s[static_cast<std::size_t>(second_row)] = ~Word{0};
                    input.t[static_cast<std::size_t>(second_carry)] = ~Word{0};
                    std::array<int, 10> first{};
                    std::array<int, 200> pair{};
                    for (int first_digit = 0; first_digit < 10; ++first_digit) {
                        State next = input;
                        first[static_cast<std::size_t>(first_digit)] =
                            reflected_multiply::dense::digitplanes<M>(
                                {next, first_digit, 1, true, false});
                        for (int second_digit = 0; second_digit < 10;
                             ++second_digit) {
                            State later = next;
                            const auto index =
                                (20U * static_cast<std::size_t>(first_digit)) +
                                (2U * static_cast<std::size_t>(second_digit));
                            pair[index] =
                                first[static_cast<std::size_t>(first_digit)];
                            pair[index + 1] =
                                reflected_multiply::dense::digitplanes<M>(
                                    {later, second_digit, 1, true, false});
                        }
                    }
                    one_digit_responses.insert(first);
                    two_digit_responses.insert(pair);
                }
            }
        }
    }
    constexpr std::size_t expected_first = M == 2 ? 30 : 20;
    if (one_digit_responses.size() != expected_first ||
        two_digit_responses.size() != 100) {
        throw std::runtime_error("invalid selected-digit response quotient");
    }
    std::mt19937_64 random(seed + static_cast<unsigned>(M));
    for (int trial = 0; trial < 3000; ++trial) {
        const int count = 1 + static_cast<int>(random() % 64);
        const int digit = static_cast<int>(random() % 10);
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
    validate<2>(2026);
    validate<5>(2026);
    std::cout << "ordered ports match independent mixed-radix oracle\n";
} catch (const std::exception &error) {
    std::cerr << error.what() << '\n';
    return 1;
} catch (...) {
    std::cerr << "unexpected exception in ordered port controls\n";
    return 1;
}
