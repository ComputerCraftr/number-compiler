// Independent literal digit replay for periodic physical 2rev10/5rev10 seeds.
#include <algorithm>
#include <array>
#include <cstdio>
#include <string>
#include <vector>

int main(int argc, char **argv) try {
    if (argc != 5)
        return 2;
    const int multiplier = std::stoi(argv[1]);
    const int ticks = std::stoi(argv[2]);
    const int denominator = std::stoi(argv[3]);
    const int repeats = std::stoi(argv[4]);
    if ((multiplier != 2 && multiplier != 5) || ticks < 0 || ticks > 4097 ||
        (denominator != 73 && denominator != 137) || repeats < 1 ||
        repeats > 16385)
        return 2;
    std::array<unsigned char, 8> word{};
    int unit = 99999999 / denominator;
    for (int i = 7; i >= 0; --i) {
        word[static_cast<std::size_t>(i)] =
            static_cast<unsigned char>(unit % 10);
        unit /= 10;
    }
    std::vector<unsigned char> old;
    old.reserve(140000);
    for (int k = 0; k < repeats; ++k)
        for (const auto d : word)
            old.push_back(d);
    std::reverse(old.begin(), old.end());
    while (old.size() > 1 && old.back() == 0)
        old.pop_back();
    std::vector<unsigned char> next;
    next.reserve(140000);
    for (int t = 0; t < ticks; ++t) {
        next.clear();
        int carry = 0;
        for (auto i = old.rbegin(); i != old.rend(); ++i) {
            const int x = multiplier * *i + carry;
            next.push_back(static_cast<unsigned char>(x % 10));
            carry = x / 10;
        }
        while (carry) {
            next.push_back(static_cast<unsigned char>(carry % 10));
            carry /= 10;
        }
        while (next.size() > 1 && next.back() == 0)
            next.pop_back();
        old.swap(next);
    }
    for (auto i = old.rbegin(); i != old.rend(); ++i)
        if (std::putchar('0' + *i) == EOF)
            return 3;
    return std::fflush(stdout) == 0 ? 0 : 3;
} catch (...) {
    return 2;
}
