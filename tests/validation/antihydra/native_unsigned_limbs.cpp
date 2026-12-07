#include <array>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <limits>

#ifdef NUMBER_COMPILER_TEST_PORTABLE_LIMBS
#undef __SIZEOF_INT128__
#endif
#include "unsigned_limbs.hpp"

int main() {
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
            for (const Limb input :
                 {Limb{0}, Limb{1}, std::numeric_limits<Limb>::max()}) {
                Limb sum_carry = input;
                const Limb sum = add(left, right, sum_carry);
                Limb borrow = input;
                const Limb difference = subtract(left, right, borrow);
                for (const Limb inlet : values) {
                    Limb product_carry = inlet;
                    const Limb product =
                        multiply_add(left, right, product_carry);
                    std::cout << left << ' ' << right << ' ' << input << ' '
                              << inlet << ' ' << product << ' ' << product_carry
                              << ' ' << sum << ' ' << sum_carry << ' '
                              << difference << ' ' << borrow << '\n';
                }
            }
        }
    }
}
