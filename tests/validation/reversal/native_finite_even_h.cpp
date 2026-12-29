#include "reflected_multiply_engine.hpp"
#include <algorithm>
#include <cassert>
#include <cstddef>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

constexpr unsigned pair_limit = 8;
constexpr int seed_limit = 1000;
constexpr int rejection_radix = 6;
struct Product {
    int radix;
    int multiplier;
};

namespace {
using Digits = std::vector<int>;
void trim(Digits &digits) {
    while (digits.size() > 1 && digits.back() == 0) {
        digits.pop_back();
    }
}
Digits number(int value, int radix) {
    Digits digits;
    do {
        digits.push_back(value % radix);
        value /= radix;
    } while (value != 0);
    return digits;
}
Digits multiply(Digits digits, Product product) {
    const auto [radix, multiplier] = product;
    int carry = 0;
    for (int &digit : digits) {
        const int total = (digit * multiplier) + carry;
        digit = total % radix;
        carry = total / radix;
    }
    while (carry != 0) {
        digits.push_back(carry % radix);
        carry /= radix;
    }
    trim(digits);
    return digits;
}
Digits physical(Digits digits, int radix, int multiplier) {
    std::reverse(digits.begin(), digits.end());
    trim(digits);
    return multiply(std::move(digits), {radix, multiplier});
}
std::string pack(Digits digits, int radix) {
    std::string cells;
    for (std::size_t pos = 0; pos < digits.size(); pos += 2) {
        const int high = pos + 1 < digits.size() ? digits[pos + 1] : 0;
        cells.push_back(static_cast<char>(digits[pos] + (radix * high)));
    }
    return cells;
}
Digits unpack(const std::string &cells, int radix) {
    Digits digits;
    for (const char raw : cells) {
        const int cell = static_cast<unsigned char>(raw);
        digits.push_back(cell % radix);
        digits.push_back(cell / radix);
    }
    trim(digits);
    return digits;
}
void check_seed(int seed, int radix, int multiplier) {
    const Digits source = number(seed, radix);
    Digits chart = source;
    std::reverse(chart.begin(), chart.end());
    trim(chart);
    const std::string packed = pack(chart, radix);
    Digits literal = physical(source, radix, multiplier);
    for (std::size_t pairs = 0; pairs <= pair_limit; ++pairs) {
        const auto result = reflected_multiply::finite_even_h_batch(
            packed, radix, multiplier, pairs);
        assert(result.completed == pairs);
        assert(multiply(unpack(result.cells, radix), {radix, multiplier}) ==
               literal);
        literal =
            physical(physical(literal, radix, multiplier), radix, multiplier);
    }
}
} // namespace
int main() try {
    for (const auto &[radix, multiplier] :
         {std::pair{6, 2}, std::pair{6, 3}, std::pair{14, 2}}) {
        for (int seed = 1; seed <= seed_limit; ++seed) {
            check_seed(seed, radix, multiplier);
        }
    }
    for (const auto &bad : {std::string(), std::string(1, '\0')}) {
        bool refused = false;
        try {
            (void)reflected_multiply::finite_even_h_batch(bad, rejection_radix,
                                                          2, 1);
        } catch (const std::invalid_argument &) {
            refused = true;
        }
        assert(refused);
    }
    return 0;
} catch (...) {
    return 1;
}
