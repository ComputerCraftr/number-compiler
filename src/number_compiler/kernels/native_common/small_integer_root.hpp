#ifndef NUMBER_COMPILER_SMALL_INTEGER_ROOT_HPP
#define NUMBER_COMPILER_SMALL_INTEGER_ROOT_HPP

#include <cstdint>
#include <limits>

namespace number_compiler::native {
inline constexpr unsigned root_u8_max =
    std::numeric_limits<std::uint8_t>::max();
constexpr unsigned root_u8_initial_trial = 8U;
// Exact floor square root of a value in [0, 255], in four bounded trials.
inline unsigned root_u8(unsigned value, unsigned &trials) {
    unsigned root = 0;
    for (unsigned bit = root_u8_initial_trial; bit != 0; bit >>= 1U) {
        const unsigned candidate = root | bit;
        ++trials;
        if (candidate * candidate <= value) {
            root = candidate;
        }
    }
    return root;
}
} // namespace number_compiler::native

#endif
