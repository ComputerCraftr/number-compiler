#ifndef NUMBER_COMPILER_NATIVE_PAIR_HALF_KICK_HPP
#define NUMBER_COMPILER_NATIVE_PAIR_HALF_KICK_HPP

#include <array>
#include <cstddef>
#include <cstdint>

namespace causal_add::phase {

// All 19 pair sums are distinct. In particular EQ 9 passes the inlet carry.
constexpr int carry(int sum, int inlet) {
    return static_cast<int>((sum > 9) || ((sum == 9) && (inlet != 0)));
}

constexpr int phase_digit(int sum, int inlet) {
    // The low residue and high-half parity reconstruct the physical digit.
    const int residue = sum % 5;
    const int parity = (sum / 5) % 2;
    const int low_wrap = static_cast<int>((inlet != 0) && (residue == 4));
    return ((residue + inlet) % 5) + (5 * ((parity + low_wrap) % 2));
}

constexpr auto digit_responses = [] {
    std::array<std::array<int, 2>, 19> responses{};
    for (std::size_t sum = 0; sum < responses.size(); ++sum) {
        for (std::size_t inlet = 0; inlet < responses[sum].size(); ++inlet) {
            responses[sum][inlet] =
                phase_digit(static_cast<int>(sum), static_cast<int>(inlet));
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
        std::uint8_t(sum),      std::uint8_t(sum % 5), std::uint8_t(sum % 2),
        std::uint8_t(sum == 9), std::uint8_t(sum > 9),
    };
}

constexpr Symbol quiet(int sum, int left, int right) {
    const int carry_sum = left + right;
    const int value = (2 * (sum - (10 * int(sum > 9)))) +
                      ((1 - (10 * int(sum == 9))) * carry_sum);
    return {
        std::uint8_t(value),
        std::uint8_t(((2 * (sum % 5)) + carry_sum) % 5),
        std::uint8_t((left + right) % 2),
        std::uint8_t((sum % 5) == 4 && left != right),
        std::uint8_t(value > 9),
    };
}

constexpr Symbol birth(int left, int right, int inlet_left, int inlet_right) {
    const int residue =
        ((left % 5) + (right % 5) + inlet_left + inlet_right) % 5;
    const int parity = (left + right + inlet_left + inlet_right) % 2;
    const int value = digit(right, inlet_left) + digit(left, inlet_right);
    return {
        std::uint8_t(value),     std::uint8_t(residue),
        std::uint8_t(parity),    std::uint8_t(residue == 4 && parity != 0),
        std::uint8_t(value > 9),
    };
}

struct Gate {
    std::uint8_t next, low, forward, high;
};

constexpr Gate cell(int sum, int reverse, int forward, int high) {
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
    for (int sum = 0; sum < 19; ++sum) {
        for (int inlet = 0; inlet < 2; ++inlet) {
            if (digit(sum, inlet) != (sum + inlet) % 10 ||
                carry(sum, inlet) != (sum + inlet) / 10) {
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
                for (int next = 0; next < 19; ++next) {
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
