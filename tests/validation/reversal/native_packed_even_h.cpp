#include "packed_even_h.hpp"
#include "rev10.hpp"
#include <cassert>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <stdexcept>
#include <string>
#include <utility>

namespace {
int step_digit(int digit, int carry, int radix, int multiplier) {
    return ((multiplier * digit) + carry) % radix;
}
int carry_digit(int digit, int radix, int multiplier) {
    return multiplier * digit / radix;
}
rev10::packed_even_h::Pair literal_pair(int previous, int current, int radix,
                                        int multiplier) {
    const int divisor = radix / multiplier;
    const int lp = previous % radix, hp = previous / radix;
    const int lo = current % radix, hi = current / radix;
    const int before =
        step_digit(hp, carry_digit(lp, radix, multiplier), radix, multiplier);
    const int first =
        step_digit(lo, carry_digit(hp, radix, multiplier), radix, multiplier);
    const int second =
        step_digit(hi, carry_digit(lo, radix, multiplier), radix, multiplier);
    const int low = step_digit(before, carry_digit(first, radix, multiplier),
                               radix, multiplier);
    const int high = step_digit(first, carry_digit(second, radix, multiplier),
                                radix, multiplier);
    return {
        static_cast<std::uint8_t>(low + (radix * high)),
        {
            carry_digit(hp, radix, multiplier),
            carry_digit(first, radix, multiplier),
            hp % divisor,
            before % divisor,
        },
        {
            carry_digit(lo, radix, multiplier),
            carry_digit(second, radix, multiplier),
            lo % divisor,
            first % divisor,
        },
    };
}
void check_pair(int radix, int multiplier) {
    const int divisor = radix / multiplier;
    for (int previous = 0; previous < radix * radix; ++previous) {
        for (int current = 0; current < radix * radix; ++current) {
            const int lp = previous % radix, hp = previous / radix;
            const int lo = current % radix, hi = current / radix;
            const int before = step_digit(
                hp, carry_digit(lp, radix, multiplier), radix, multiplier);
            const int first = step_digit(lo, carry_digit(hp, radix, multiplier),
                                         radix, multiplier);
            const int second = step_digit(
                hi, carry_digit(lo, radix, multiplier), radix, multiplier);
            const int low =
                step_digit(before, carry_digit(first, radix, multiplier), radix,
                           multiplier);
            const int high =
                step_digit(first, carry_digit(second, radix, multiplier), radix,
                           multiplier);
            const auto actual = rev10::packed_even_h::pair(previous, current,
                                                           radix, multiplier);
            assert(actual.cell == low + (radix * high));
            assert(actual.low.c1 == carry_digit(hp, radix, multiplier));
            assert(actual.low.c2 == carry_digit(first, radix, multiplier));
            assert(actual.low.r1 == hp % divisor &&
                   actual.low.r2 == before % divisor);
            assert(actual.high.c1 == carry_digit(lo, radix, multiplier));
            assert(actual.high.c2 == carry_digit(second, radix, multiplier));
            assert(actual.high.r1 == lo % divisor &&
                   actual.high.r2 == first % divisor);
            const auto encoded =
                rev10::packed_even_h::token(actual.low, multiplier, divisor);
            const auto decoded =
                rev10::packed_even_h::decode(encoded, multiplier, divisor);
            assert(decoded.c1 == actual.low.c1 && decoded.c2 == actual.low.c2 &&
                   decoded.r1 == actual.low.r1 && decoded.r2 == actual.low.r2);
            assert(rev10::packed_even_h::token(actual.low, multiplier,
                                               divisor) < radix * radix);
            assert(rev10::packed_even_h::token(actual.high, multiplier,
                                               divisor) < radix * radix);
        }
    }
}
void check_ring(int radix, int multiplier) {
    std::string source;
    source.push_back(static_cast<char>(1));
    source.push_back(static_cast<char>((radix * radix) - 1));
    source.push_back(static_cast<char>(radix + 2));
    constexpr std::size_t steps = 5;
    auto current = source;
    std::string expected_ports;
    for (std::size_t step = 0; step < steps; ++step) {
        auto next = current;
        for (std::size_t index = 0; index < current.size(); ++index) {
            const auto prior = static_cast<unsigned char>(
                current[(index + current.size() - 1) % current.size()]);
            const auto value = static_cast<unsigned char>(current[index]);
            const auto action = literal_pair(prior, value, radix, multiplier);
            const int divisor = radix / multiplier;
            const auto encode = [multiplier, divisor](const auto &port) {
                return (((((port.c1 * multiplier) + port.c2) * divisor) +
                         port.r1) *
                        divisor) +
                       port.r2;
            };
            next[index] = static_cast<char>(action.cell);
            expected_ports.push_back(static_cast<char>(encode(action.low)));
            expected_ports.push_back(static_cast<char>(encode(action.high)));
        }
        current.swap(next);
    }
    auto result = rev10::packed_even_h_batch(source, radix, multiplier, steps,
                                             expected_ports.size());
    assert(result.cells == current && result.ports == expected_ports);
    auto endpoint_only =
        rev10::packed_even_h_batch(source, radix, multiplier, steps, 0);
    assert(endpoint_only.cells == current && endpoint_only.ports.empty());
    bool refused = false;
    try {
        (void)rev10::packed_even_h_batch(source, radix, multiplier, steps,
                                         expected_ports.size() - 1);
    } catch (const std::invalid_argument &) {
        refused = true;
    }
    assert(refused);
}
} // namespace
int main() try {
    for (const auto &[radix, multiplier] : {
             std::pair{6, 2},
             std::pair{6, 3},
             std::pair{14, 2},
             std::pair{10, 2},
             std::pair{10, 5},
         }) {
        check_pair(radix, multiplier);
        check_ring(radix, multiplier);
    }
    bool refused = false;
    try {
        (void)rev10::packed_even_h_batch("\x01", 6, 4, 1, 2);
    } catch (const std::invalid_argument &) {
        refused = true;
    }
    assert(refused);
} catch (...) {
    return 1;
}
