// Independent literal orbit for the development check. Store only the two
// comparison cycles, alternating the units and leading ends of the word.
#include <algorithm>
#include <array>
#include <cstddef>
#include <fstream>
#include <iostream>
#include <vector>

namespace {
constexpr std::size_t start = 180000;
constexpr std::size_t ticks = start + (std::size_t{2} * 576 * 4);
constexpr std::size_t columns = 5670;
using Digits = std::vector<char>;

void step(const Digits &word, Digits &next, std::size_t &width) {
    int carry = 0;
    for (std::size_t index = 0; index < width; ++index) {
        const int value = (2 * word[width - 1 - index]) + carry;
        next[index] = static_cast<char>(value % 10);
        carry = value / 10;
    }
    if (carry != 0) {
        next[width++] = static_cast<char>(carry);
    }
    while (width > 1 && next[width - 1] == 0) {
        --width;
    }
}
} // namespace

int main(int argc, char **argv) try {
    if (argc != 2) {
        return 2;
    }
    std::ofstream trace(argv[1], std::ios::binary);
    if (!trace) {
        return 3;
    }
    // At most one new digit per tick.
    Digits word(ticks + 3);
    Digits next(word.size());
    word[0] = 6;
    word[1] = 9;
    word[2] = 1;
    std::size_t width = 3;
    std::array<char, columns> leading{};
    for (std::size_t tick = 0; tick < ticks; ++tick) {
        if (tick >= start) {
            if (width < columns) {
                return 4;
            }
            if (tick == start) {
                std::cerr << "anchor=" << tick << " width=" << width
                          << " low=" << static_cast<int>(word[0])
                          << static_cast<int>(word[1])
                          << " high=" << static_cast<int>(word[width - 1])
                          << static_cast<int>(word[width - 2]) << '\n';
            }
            if (tick % 2 == 0) {
                trace.write(word.data(), columns);
            } else {
                std::reverse_copy(word.data() + width - columns,
                                  word.data() + width, leading.begin());
                trace.write(leading.data(), columns);
            }
            if (!trace) {
                return 5;
            }
        }
        step(word, next, width);
        word.swap(next);
    }
    trace.close();
    return trace ? 0 : 5;
} catch (...) {
    return 6;
}
