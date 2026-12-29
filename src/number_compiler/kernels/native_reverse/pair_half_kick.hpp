#ifndef NUMBER_COMPILER_NATIVE_PAIR_HALF_KICK_HPP
#define NUMBER_COMPILER_NATIVE_PAIR_HALF_KICK_HPP

#include <array>
#include <cstddef>
#include <cstdint>

namespace causal_add::phase {
constexpr int sum_count = 19;
constexpr int equal_sum = 9;
constexpr std::uint32_t maximum_sum = 18U;
constexpr int decimal_base = 10;
constexpr int half_base = 5;

// All sum_count pair sums are distinct. In particular EQ equal_sum passes the
// inlet carry.
constexpr int carry(int sum, int inlet) {
    return static_cast<int>((sum > equal_sum) ||
                            ((sum == equal_sum) && (inlet != 0)));
}

struct DigitInput {
    int sum;
    int inlet;
};
constexpr int phase_digit(DigitInput input) {
    const auto [sum, inlet] = input;
    // The low residue and high-half parity reconstruct the physical digit.
    const int residue = sum % half_base;
    const int parity = (sum / half_base) % 2;
    const int low_wrap = static_cast<int>((inlet != 0) && (residue == 4));
    return ((residue + inlet) % half_base) +
           (half_base * ((parity + low_wrap) % 2));
}

constexpr auto digit_responses = [] {
    std::array<std::array<int, 2>, sum_count> responses{};
    for (std::size_t sum = 0; sum < responses.size(); ++sum) {
        for (std::size_t inlet = 0; inlet < responses[sum].size(); ++inlet) {
            responses[sum][inlet] =
                phase_digit({static_cast<int>(sum), static_cast<int>(inlet)});
        }
    }
    return responses;
}();

constexpr int digit(int sum, int inlet) {
    return digit_responses[static_cast<std::size_t>(sum)]
                          [static_cast<std::size_t>(inlet)];
}

struct Symbol {
    std::uint8_t sum, residue, parity, eq, gt;
};

constexpr Symbol atom(int sum) {
    return {
        std::uint8_t(sum),
        std::uint8_t(sum % half_base),
        std::uint8_t(sum % 2),
        std::uint8_t(sum == equal_sum),
        std::uint8_t(sum > equal_sum),
    };
}

constexpr Symbol quiet(int sum, int left, int right) {
    const int carry_sum = left + right;
    const int value =
        (2 * (sum - (decimal_base * int(sum > equal_sum)))) +
        ((1 - (decimal_base * int(sum == equal_sum))) * carry_sum);
    return {
        std::uint8_t(value),
        std::uint8_t(((2 * (sum % half_base)) + carry_sum) % half_base),
        std::uint8_t((left + right) % 2),
        std::uint8_t((sum % half_base) == 4 && left != right),
        std::uint8_t(value > equal_sum),
    };
}

constexpr Symbol birth(int left, int right, int inlet_left, int inlet_right) {
    const int residue =
        ((left % half_base) + (right % half_base) + inlet_left + inlet_right) %
        half_base;
    const int parity = (left + right + inlet_left + inlet_right) % 2;
    const int value = digit(right, inlet_left) + digit(left, inlet_right);
    return {
        std::uint8_t(value),
        std::uint8_t(residue),
        std::uint8_t(parity),
        std::uint8_t(residue == 4 && parity != 0),
        std::uint8_t(value > equal_sum),
    };
}

struct Gate {
    std::uint8_t next, low, forward, high;
};

struct GateInput {
    int sum;
    int reverse;
    int forward;
    int high;
};
constexpr Gate cell(GateInput input) {
    const auto [sum, reverse, forward, high] = input;
    const int upper = digit(sum, forward);
    const int lower = digit(sum, reverse);
    return {
        std::uint8_t(lower + (high != 0 ? high - 1 : upper)),
        std::uint8_t(lower),
        std::uint8_t(carry(sum, reverse)),
        std::uint8_t(upper),
    };
}

constexpr bool verify() {
    for (int sum = 0; sum < sum_count; ++sum) {
        for (int inlet = 0; inlet < 2; ++inlet) {
            if (digit(sum, inlet) != (sum + inlet) % decimal_base ||
                carry(sum, inlet) != (sum + inlet) / decimal_base) {
                return false;
            }
            for (int other = 0; other < 2; ++other) {
                const auto observed = quiet(sum, inlet, other);
                const auto expected =
                    atom(digit(sum, inlet) + digit(sum, other));
                if (observed.sum != expected.sum ||
                    observed.residue != expected.residue ||
                    observed.parity != expected.parity ||
                    observed.eq != expected.eq || observed.gt != expected.gt) {
                    return false;
                }
                for (int next = 0; next < sum_count; ++next) {
                    const auto joined = birth(sum, next, inlet, other);
                    const auto literal =
                        atom(digit(next, inlet) + digit(sum, other));
                    if (joined.sum != literal.sum ||
                        joined.residue != literal.residue ||
                        joined.parity != literal.parity ||
                        joined.eq != literal.eq || joined.gt != literal.gt) {
                        return false;
                    }
                }
            }
        }
    }
    return true;
}
static_assert(verify());

} // namespace causal_add::phase

#endif // NUMBER_COMPILER_NATIVE_PAIR_HALF_KICK_HPP
