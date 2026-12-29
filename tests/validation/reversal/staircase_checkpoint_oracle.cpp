// Independent cyclic-integer staircase oracle. Arguments are decimal pair
// indices.
#include <algorithm>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Word = std::uint64_t;
constexpr Word modulus = 9'999'999'999ULL;
constexpr Word period = 39'591'935ULL;
constexpr int decimal_digits = 10;
constexpr Word decimal_radix = 10;
constexpr Word anchor = 9'876'543'210ULL;

Word reverse10(Word value) {
    Word result = 0;
    for (int column = 0; column < decimal_digits; ++column) {
        result = (result * decimal_radix) + (value % decimal_radix);
        value /= decimal_radix;
    }
    return result;
}

Word sheet(Word value) { return reverse10((2 * value) % modulus); }

Word index_mod_period(const std::string &text, Word index_period) {
    Word result = 0;
    if (text.empty()) {
        throw std::invalid_argument("empty index");
    }
    for (const char ch : text) {
        if (ch < '0' || ch > '9') {
            throw std::invalid_argument("invalid index");
        }
        result = ((decimal_radix * result) + static_cast<Word>(ch - '0')) %
                 index_period;
    }
    return result;
}
} // namespace

int main(int argc, char **argv) try {
    std::vector<Word> indices;
    const bool ticks = argc > 1 && std::string(argv[1]) == "--ticks";
    for (int column = ticks ? 2 : 1; column < argc; ++column) {
        indices.push_back(
            index_mod_period(argv[column], ticks ? 2 * period : period));
    }
    std::sort(indices.begin(), indices.end());
    indices.erase(std::unique(indices.begin(), indices.end()), indices.end());
    Word current = anchor;
    Word phase = 0;
    for (const Word index : indices) {
        const Word pair = ticks ? index / 2 : index;
        while (phase < pair) {
            current = sheet(sheet(current));
            ++phase;
        }
        // Internal staircase words use the reverse of the physical numeral.
        const Word output =
            ticks && index % 2 != 0 ? (2 * current) % modulus : current;
        std::cout << index << ' ' << std::setfill('0')
                  << std::setw(decimal_digits) << reverse10(output) << '\n';
    }
} catch (...) {
    return 2;
}
