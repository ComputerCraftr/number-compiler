// Independent literal digit replay for periodic physical 2rev10/5rev10 seeds.
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdio>
#include <string>
#include <vector>

namespace {
constexpr int kArgumentCount = 5;
constexpr int kFiveMultiplier = 5;
constexpr int kMaximumTicks = 4097;
constexpr int kDenominator73 = 73;
constexpr int kDenominator137 = 137;
constexpr int kMaximumRepeats = 16385;
constexpr std::size_t kPeriodDigits = 8;
constexpr int kPeriodNumerator = 99999999;
constexpr int kLastPeriodIndex = 7;
constexpr int kDecimalRadix = 10;
constexpr std::size_t kReservedDigits = 140000;
} // namespace

int main(int argc, char **argv) try {
    if (argc != kArgumentCount) {
        return 2;
    }
    const int multiplier = std::stoi(argv[1]);
    const int ticks = std::stoi(argv[2]);
    const int denominator = std::stoi(argv[3]);
    const int repeats = std::stoi(argv[4]);
    if ((multiplier != 2 && multiplier != kFiveMultiplier) || ticks < 0 ||
        ticks > kMaximumTicks ||
        (denominator != kDenominator73 && denominator != kDenominator137) ||
        repeats < 1 || repeats > kMaximumRepeats) {
        return 2;
    }
    std::array<unsigned char, kPeriodDigits> word{};
    int unit = kPeriodNumerator / denominator;
    for (int index = kLastPeriodIndex; index >= 0; --index) {
        word[static_cast<std::size_t>(index)] =
            static_cast<unsigned char>(unit % kDecimalRadix);
        unit /= kDecimalRadix;
    }
    std::vector<unsigned char> old;
    old.reserve(kReservedDigits);
    for (int repeat = 0; repeat < repeats; ++repeat) {
        for (const auto digit : word) {
            old.push_back(digit);
        }
    }
    std::reverse(old.begin(), old.end());
    while (old.size() > 1 && old.back() == 0) {
        old.pop_back();
    }
    std::vector<unsigned char> next;
    next.reserve(kReservedDigits);
    for (int tick = 0; tick < ticks; ++tick) {
        next.clear();
        int carry = 0;
        for (auto digit = old.rbegin(); digit != old.rend(); ++digit) {
            const int value = (multiplier * *digit) + carry;
            next.push_back(static_cast<unsigned char>(value % kDecimalRadix));
            carry = value / kDecimalRadix;
        }
        while (carry != 0) {
            next.push_back(static_cast<unsigned char>(carry % kDecimalRadix));
            carry /= kDecimalRadix;
        }
        while (next.size() > 1 && next.back() == 0) {
            next.pop_back();
        }
        old.swap(next);
    }
    for (auto digit = old.rbegin(); digit != old.rend(); ++digit) {
        if (std::putchar('0' + *digit) == EOF) {
            return 3;
        }
    }
    return std::fflush(stdout) == 0 ? 0 : 3;
} catch (...) {
    return 2;
}
