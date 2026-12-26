#ifndef NUMBER_COMPILER_NATIVE_REVERSE_XOR_PI_SOURCE_HPP
#define NUMBER_COMPILER_NATIVE_REVERSE_XOR_PI_SOURCE_HPP

#include "../native_common/certified_pi.hpp"
#include "xor_rational_query.hpp"
#include <array>
#include <cstdint>

namespace xor_pi_source {
using Context = number_compiler::native::certified_pi::SourceContext;
inline bool
refine(void *opaque, unsigned target,
       std::array<std::uint8_t, xor_rational_query::max_digits> &digits) {
    if (target != 0U && target != 8U && target != 16U && target != 32U) {
        return false;
    }
    return number_compiler::native::certified_pi::refine(
        *static_cast<Context *>(opaque), target, digits);
}
inline unsigned precision_cost(void *opaque) {
    return static_cast<Context *>(opaque)->source_cost;
}
} // namespace xor_pi_source
#endif
