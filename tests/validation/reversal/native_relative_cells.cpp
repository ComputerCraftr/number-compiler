#include "relative_return.hpp"
#include <cstdio>
#include <initializer_list>

constexpr int decimal_radix = 10;

int main() {
    for (const int multiplier : {2, 5}) {
        for (int left = 0; left < decimal_radix; ++left) {
            for (int digit = 0; digit < decimal_radix; ++digit) {
                for (int right = 0; right < decimal_radix; ++right) {
                    std::putchar('0' + reflected_multiply::relative_cell(
                                           multiplier,
                                           decimal_radix / multiplier, left,
                                           digit, right));
                }
            }
        }
    }
}
