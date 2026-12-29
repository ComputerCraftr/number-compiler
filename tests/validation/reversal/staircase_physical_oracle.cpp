// Literal physical double-reversal orbit; digits are stored units first.
#include <cstddef>
#include <iostream>
#include <vector>

namespace {
constexpr int decimal_radix = 10;
}

int main() try {
    constexpr std::size_t source_tick = 18'272;
    constexpr std::size_t target_tick = 18'294;
    constexpr std::size_t target_position = 4'189;
    std::vector<unsigned char> row(target_tick + 2);
    std::vector<unsigned char> next(row.size());
    std::size_t width = 1;
    row[0] = 1;
    for (std::size_t tick = 0; tick <= target_tick; ++tick) {
        if (tick == source_tick) {
            for (std::size_t column = 0; column < width; ++column) {
                std::cout << static_cast<char>('0' + row[column]);
            }
            std::cout << '\n';
        }
        if (tick == target_tick) {
            if (target_position >= width) {
                return 1;
            }
            std::cout << static_cast<char>('0' + row[target_position]) << '\n';
            break;
        }
        int carry = 0;
        for (std::size_t column = 0; column < width; ++column) {
            const int value = (2 * row[width - 1 - column]) + carry;
            next[column] = static_cast<unsigned char>(value % decimal_radix);
            carry = value / decimal_radix;
        }
        if (carry != 0) {
            next[width++] = static_cast<unsigned char>(carry);
        }
        while (width > 1 && next[width - 1] == 0) {
            --width;
        }
        row.swap(next);
    }
} catch (...) {
    return 2;
}
