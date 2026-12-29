#ifndef NUMBER_COMPILER_NATIVE_HASH_MIX_HPP
#define NUMBER_COMPILER_NATIVE_HASH_MIX_HPP

#include <cstdint>

namespace number_compiler::native {

// SplitMix64 finalizer. Unsigned overflow is part of the hash operation.
constexpr std::uint64_t mix64(std::uint64_t value) noexcept {
    constexpr unsigned first_shift = 30U;
    constexpr unsigned second_shift = 27U;
    constexpr unsigned final_shift = 31U;
    value = (value ^ (value >> first_shift)) * UINT64_C(0xbf58476d1ce4e5b9);
    value = (value ^ (value >> second_shift)) * UINT64_C(0x94d049bb133111eb);
    return value ^ (value >> final_shift);
}

} // namespace number_compiler::native

#endif
