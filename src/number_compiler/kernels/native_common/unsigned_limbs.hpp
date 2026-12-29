#ifndef NUMBER_COMPILER_UNSIGNED_LIMBS_HPP
#define NUMBER_COMPILER_UNSIGNED_LIMBS_HPP

#include <array>
#include <cstddef>
#include <cstdint>
#include <limits>

namespace number_compiler::native {
using Limb = std::uint64_t;
inline constexpr unsigned limb_width_bits = std::numeric_limits<Limb>::digits;
#ifdef __SIZEOF_INT128__
using DoubleLimb = __uint128_t;
#endif

template <std::size_t N> using Limbs = std::array<Limb, N>;

inline Limb multiply_add(Limb value, Limb gain, Limb &carry) {
#ifdef __SIZEOF_INT128__
    const DoubleLimb product = (DoubleLimb(value) * gain) + carry;
    carry = static_cast<Limb>(product >> limb_width_bits);
    return static_cast<Limb>(product);
#else
    constexpr Limb low32 = 0xffffffffULL;
    const Limb value_low = value & low32, value_high = value >> 32U;
    const Limb gain_low = gain & low32, gain_high = gain >> 32U;
    const Limb bottom = value_low * gain_low;
    const Limb middle = (value_high * gain_low) + (bottom >> 32U);
    const Limb joined = (middle & low32) + (value_low * gain_high);
    const Limb low = (joined << 32U) | (bottom & low32);
    const Limb result = low + carry;
    carry = (value_high * gain_high) + (middle >> 32U) + (joined >> 32U) +
            static_cast<Limb>(result < low);
    return result;
#endif
}

inline Limb add(Limb left, Limb right, Limb &carry) {
#ifdef __SIZEOF_INT128__
    const DoubleLimb sum = DoubleLimb(left) + right + carry;
    carry = static_cast<Limb>(sum >> limb_width_bits);
    return static_cast<Limb>(sum);
#else
    const Limb first = left + right;
    const Limb result = first + carry;
    carry = static_cast<Limb>(first < left) + static_cast<Limb>(result < first);
    return result;
#endif
}

struct LimbDifference {
    Limb minuend;
    Limb subtrahend;
};

inline Limb subtract(const LimbDifference &operands, Limb &borrow) {
    const Limb left = operands.minuend;
    const Limb right = operands.subtrahend;
#ifdef __SIZEOF_INT128__
    const DoubleLimb subtrahend = DoubleLimb(right) + borrow;
    borrow = static_cast<Limb>(DoubleLimb(left) < subtrahend);
    return left - static_cast<Limb>(subtrahend);
#else
    const Limb first = left - right;
    const Limb result = first - borrow;
    borrow = static_cast<Limb>(left < right || first < borrow);
    return result;
#endif
}
} // namespace number_compiler::native

#endif
