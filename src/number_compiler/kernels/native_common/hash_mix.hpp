#ifndef NUMBER_COMPILER_NATIVE_HASH_MIX_HPP
#define NUMBER_COMPILER_NATIVE_HASH_MIX_HPP

#include <cstdint>

namespace number_compiler::native {

// SplitMix64 finalizer. Unsigned overflow is part of the hash operation.
constexpr std::uint64_t mix64(std::uint64_t value) noexcept {
    value = (value ^ (value >> 30U)) * UINT64_C(0xbf58476d1ce4e5b9);
    value = (value ^ (value >> 27U)) * UINT64_C(0x94d049bb133111eb);
    return value ^ (value >> 31U);
}

} // namespace number_compiler::native

#endif
