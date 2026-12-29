#include "reflected_multiply_engine.hpp"

#include <algorithm>
#include <cstdint>
#include <exception>
#include <iostream>
#include <stdexcept>
#include <stdlib.h>
#include <string>

namespace reflected_multiply {
extern std::uint64_t dispatch_test_committed, dispatch_test_resumed;
void dispatch_test_event(int event);
void dispatch_test_event([[maybe_unused]] int event) {}
} // namespace reflected_multiply

constexpr int decimal_radix = 10;
constexpr int source_repeats = 512;
constexpr int target_ticks = 1027;
constexpr int expected_committed = 64;
constexpr int expected_resumed = 192;
struct LiteralOptions {
    int multiplier;
    int ticks;
};
static std::string literal(std::string value, LiteralOptions options) {
    auto [multiplier, ticks] = options;
    while (ticks-- > 0) {
        std::string out;
        int carry = 0;
        for (const char digit : value) {
            const int product = (multiplier * (digit - '0')) + carry;
            out += static_cast<char>('0' + (product % decimal_radix));
            carry = product / decimal_radix;
        }
        while (carry != 0) {
            out += static_cast<char>('0' + (carry % decimal_radix));
            carry /= decimal_radix;
        }
        std::reverse(out.begin(), out.end());
        const auto first = out.find_first_not_of('0');
        value = first == std::string::npos ? "0" : out.substr(first);
    }
    return value;
}

int main() try {
    setenv("NUMBER_COMPILER_ENABLE_REV10_DENSE", "1", 1);
    setenv("NUMBER_COMPILER_REV10_MACRO", "1", 1);
    setenv("NUMBER_COMPILER_REV10_CARTIER", "1", 1);
    unsetenv("NUMBER_COMPILER_ENABLE_REV10_FRONT");
    std::string source;
    for (int repeat = 0; repeat < source_repeats; ++repeat) {
        source += "4158";
    }
    source += '7';
    for (int repeat = 0; repeat < source_repeats; ++repeat) {
        source += "5148";
    }
    for (const int multiplier : {2, 5}) {
        const auto result = reflected_multiply::nth(
            source, multiplier, target_ticks, "diagonal", 3);
        if (result.digits != literal(source, {multiplier, target_ticks}) ||
            result.stats.macro_refusals != 1 || result.stats.macro_bands != 4 ||
            result.stats.cartier_regions != 2 || result.stats.tiles != 0 ||
            reflected_multiply::dispatch_test_committed != expected_committed ||
            reflected_multiply::dispatch_test_resumed != expected_resumed) {
            throw std::runtime_error("lowered-cap Cartier continuation failed");
        }
        std::cout << multiplier << ' ' << result.digits << '\n';
    }
} catch (const std::exception &error) {
    std::cerr << error.what() << '\n';
    return 1;
}
