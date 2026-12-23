// Independent literal digit replay for periodic physical 2rev10/5rev10 seeds.
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdio>
#include <string>
#include <vector>

int main(int argc, char **argv) try {
    if (argc != 5) {
        return 2;
    }
    const int multiplier = std::stoi(argv[1]);
    const int ticks = std::stoi(argv[2]);
    const int denominator = std::stoi(argv[3]);
    const int repeats = std::stoi(argv[4]);
    if ((multiplier != 2 && multiplier != 5) || ticks < 0 || ticks > 4097 ||
        (denominator != 73 && denominator != 137) || repeats < 1 ||
        repeats > 16385) {
        return 2;
    }
    std::array<unsigned char, 8> word{};
    int unit = 99999999 / denominator;
    for (int index = 7; index >= 0; --index) {
        word[static_cast<std::size_t>(index)] =
            static_cast<unsigned char>(unit % 10);
        unit /= 10;
    }
    std::vector<unsigned char> old;
    old.reserve(140000);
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
    next.reserve(140000);
    for (int tick = 0; tick < ticks; ++tick) {
        next.clear();
        int carry = 0;
        for (auto digit = old.rbegin(); digit != old.rend(); ++digit) {
            const int value = (multiplier * *digit) + carry;
            next.push_back(static_cast<unsigned char>(value % 10));
            carry = value / 10;
        }
        while (carry != 0) {
            next.push_back(static_cast<unsigned char>(carry % 10));
            carry /= 10;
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
