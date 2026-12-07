#include "unsigned_limbs.hpp"

#include <cstdint>
#include <iostream>
#include <limits>

int main() {
#if defined(__SIZEOF_INT128__)
    using namespace number_compiler::native;
    constexpr Limb values[] = {0,
                               1,
                               2,
                               0xffffffffULL,
                               0x100000000ULL,
                               0xfffffffffffffffeULL,
                               std::numeric_limits<Limb>::max()};
    for (const Limb left : values) {
        for (const Limb right : values) {
            for (const Limb input : {Limb{0}, Limb{1}}) {
                Limb product_carry = input;
                const Limb product = multiply_add(left, right, product_carry);
                Limb sum_carry = input;
                const Limb sum = add(left, right, sum_carry);
                Limb borrow = input;
                const Limb difference = subtract(left, right, borrow);
                std::cout << left << ' ' << right << ' ' << input << ' '
                          << product << ' ' << product_carry << ' ' << sum
                          << ' ' << sum_carry << ' ' << difference << ' '
                          << borrow << '\n';
            }
        }
    }
#endif
}
