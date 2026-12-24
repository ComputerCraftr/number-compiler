#include "relative_return.hpp"
#include <cstdio>
#include <initializer_list>

int main() {
    for (const int multiplier : {2, 5}) {
        for (int left = 0; left < 10; ++left) {
            for (int digit = 0; digit < 10; ++digit) {
                for (int right = 0; right < 10; ++right) {
                    std::putchar('0' + reflected_multiply::relative_cell(
                                           multiplier, 10 / multiplier, left,
                                           digit, right));
                }
            }
        }
    }
}
