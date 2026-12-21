// Generate fixed ten-column staircase checkpoints from alternating cyclic
// carries.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>

int main(int argc, char **argv) {
    if (argc != 2) {
        return 2;
    }
    constexpr std::uint32_t half = 39'591'935;
    constexpr std::uint32_t spacing = 4'000;
    std::array<std::uint8_t, 10> word{0, 1, 2, 3, 4, 5, 6, 7, 8, 9};
    std::ofstream out(argv[1], std::ios::binary | std::ios::trunc);
    if (!out) {
        return 3;
    }
    auto write_word = [&]() {
        for (std::size_t i = 0; i < word.size(); i += 2) {
            out.put(static_cast<char>((word[i] << 4) | word[i + 1]));
        }
    };
    write_word();
    for (std::uint32_t tick = 0; tick < half; ++tick) {
        std::array<std::uint8_t, 10> next{};
        for (std::size_t i = 0; i < word.size(); ++i) {
            const auto neighbor = (i + (tick % 2 == 0 ? 9 : 1)) % 10;
            next[i] = static_cast<std::uint8_t>(
                (2 * word[i] + (word[neighbor] >= 5)) % 10);
        }
        word = next;
        if ((tick + 1) % spacing == 0 || tick + 1 == half) {
            write_word();
        }
    }
    constexpr std::array<std::uint8_t, 10> expected{9, 0, 1, 2, 3,
                                                    4, 5, 6, 7, 8};
    if (word != expected || !out) {
        std::cerr << "half-orbit endpoint mismatch\n";
        return 4;
    }
}
