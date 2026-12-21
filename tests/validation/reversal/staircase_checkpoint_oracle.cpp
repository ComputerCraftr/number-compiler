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

Word reverse10(Word value) {
    Word result = 0;
    for (int i = 0; i < 10; ++i) {
        result = result * 10 + value % 10;
        value /= 10;
    }
    return result;
}

Word sheet(Word value) { return reverse10((2 * value) % modulus); }

Word index_mod_period(const std::string &text) {
    Word result = 0;
    if (text.empty()) {
        throw std::invalid_argument("empty index");
    }
    for (const char ch : text) {
        if (ch < '0' || ch > '9') {
            throw std::invalid_argument("invalid index");
        }
        result = (10 * result + static_cast<Word>(ch - '0')) % period;
    }
    return result;
}
} // namespace

int main(int argc, char **argv) {
    std::vector<Word> indices;
    for (int i = 1; i < argc; ++i) {
        indices.push_back(index_mod_period(argv[i]));
    }
    std::sort(indices.begin(), indices.end());
    indices.erase(std::unique(indices.begin(), indices.end()), indices.end());
    Word current = 9'876'543'210ULL;
    Word phase = 0;
    for (const Word index : indices) {
        while (phase < index) {
            current = sheet(sheet(current));
            ++phase;
        }
        // Internal staircase words use the reverse of the physical numeral.
        std::cout << index << ' ' << std::setfill('0') << std::setw(10)
                  << reverse10(current) << '\n';
    }
}
