#include "small_integer_root.hpp"
#include <iostream>

int main() {
    for (unsigned value = 0; value <= 255; ++value) {
        unsigned trials = 0;
        const unsigned root = number_compiler::native::root_u8(value, trials);
        std::cout << value << ' ' << root << ' ' << trials << '\n';
    }
}
