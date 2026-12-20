#include "cartier_lie_ring.hpp"
#include <iostream>
#include <string>

int main() try {
    std::string word;
    while (std::cin >> word) {
        const auto result = rev10::cartier::canonical(word);
        std::cout << result.word << ' ' << result.phase << '\n';
    }
    return 0;
} catch (...) {
    return 1;
}
