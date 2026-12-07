#ifndef NUMBER_COMPILER_UNSIGNED_LIMBS_HPP
#define NUMBER_COMPILER_UNSIGNED_LIMBS_HPP

#include <array>
#include <cstddef>
#include <cstdint>

#if defined(__SIZEOF_INT128__)
namespace number_compiler::native {
using Limb = std::uint64_t;
using DoubleLimb = unsigned __int128;

template <std::size_t N> using Limbs = std::array<Limb, N>;

inline Limb multiply_add(Limb value, Limb gain, Limb &carry) {
    const DoubleLimb product = DoubleLimb(value) * gain + carry;
    carry = static_cast<Limb>(product >> 64U);
    return static_cast<Limb>(product);
}

inline Limb add(Limb left, Limb right, Limb &carry) {
    const DoubleLimb sum = DoubleLimb(left) + right + carry;
    carry = static_cast<Limb>(sum >> 64U);
    return static_cast<Limb>(sum);
}

inline Limb subtract(Limb left, Limb right, Limb &borrow) {
    const DoubleLimb subtrahend = DoubleLimb(right) + borrow;
    borrow = DoubleLimb(left) < subtrahend;
    return left - static_cast<Limb>(subtrahend);
}
} // namespace number_compiler::native
#endif

#endif
