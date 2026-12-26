#ifndef NUMBER_COMPILER_NATIVE_REVERSE_XOR_ROOT_SOURCE_HPP
#define NUMBER_COMPILER_NATIVE_REVERSE_XOR_ROOT_SOURCE_HPP

#include "../native_common/python_unsigned_limbs.hpp"
#include "../native_common/unsigned_limbs.hpp"
#include "xor_rational_query.hpp"
#include <Python.h>

#include <array>
#include <cstddef>
#include <cstdint>

namespace xor_root_source {
struct Owned {
    PyObject *value;
    explicit Owned(PyObject *object) : value(object) {}
    ~Owned() { Py_XDECREF(value); }
    Owned(const Owned &) = delete;
    Owned &operator=(const Owned &) = delete;
};

struct Context {
    unsigned numerator;
    unsigned denominator;
    unsigned whole;
    PyObject *isqrt;
    unsigned calls{};
    unsigned shifts{};
    unsigned divisions{};
    unsigned native_divisions{};
    std::array<bool, 3> known{};
    std::array<std::array<std::uint8_t, xor_rational_query::max_digits>, 3>
        cached{};
};

inline PyObject *square_root(Context &context, PyObject *value) {
    auto *result = PyObject_CallOneArg(context.isqrt, value);
    if (result != nullptr) {
        ++context.calls;
        if (PyLong_CheckExact(result) == 0) {
            Py_DECREF(result);
            PyErr_SetString(PyExc_TypeError,
                            "root source returned a non-integer");
            return nullptr;
        }
    }
    return result;
}

inline bool small_sqrt(Context &context, unsigned value, unsigned &out) {
    if (value < 2U) {
        out = value;
        return true;
    }
    Owned argument(PyLong_FromUnsignedLong(value));
    if (argument.value == nullptr) {
        return false;
    }
    Owned result(square_root(context, argument.value));
    if (result.value == nullptr) {
        return false;
    }
    const auto value_out = PyLong_AsUnsignedLong(result.value);
    if (PyErr_Occurred() != nullptr || value_out > 255U) {
        return false;
    }
    out = static_cast<unsigned>(value_out);
    return true;
}

inline bool
refine(void *opaque, unsigned target,
       std::array<std::uint8_t, xor_rational_query::max_digits> &digits) {
    auto &context = *static_cast<Context *>(opaque);
    if (target != 8U && target != 16U && target != 32U) {
        return false;
    }
    unsigned slot = 0U;
    if (target == 16U) {
        slot = 1U;
    } else if (target == 32U) {
        slot = 2U;
    }
    if (context.known[slot]) {
        digits = context.cached[slot];
        return true;
    }
    Owned numerator(PyLong_FromUnsignedLong(context.numerator));
    Owned shift(PyLong_FromUnsignedLong(6UL * target));
    Owned denominator(PyLong_FromUnsignedLong(context.denominator));
    if (numerator.value == nullptr || shift.value == nullptr ||
        denominator.value == nullptr) {
        return false;
    }
    ++context.shifts;
    Owned scaled(PyNumber_Lshift(numerator.value, shift.value));
    if (scaled.value == nullptr) {
        return false;
    }
    ++context.divisions;
    Owned quotient(PyNumber_FloorDivide(scaled.value, denominator.value));
    if (quotient.value == nullptr) {
        return false;
    }
    Owned root(square_root(context, quotient.value));
    if (root.value == nullptr) {
        return false;
    }
    number_compiler::native::Limbs<2> limbs{};
    const auto used =
        number_compiler::native::read_unsigned_limbs(root.value, limbs);
    if (used < 0 || static_cast<std::size_t>(used) > sizeof(limbs)) {
        return false;
    }
    const auto octet = [&limbs](unsigned position) -> unsigned {
        const auto bit = 3U * position;
        const auto limb = bit / 64U;
        const auto shift_bits = bit % 64U;
        auto value = limbs[limb] >> shift_bits;
        if (shift_bits > 61U && limb + 1U < limbs.size()) {
            value |= limbs[limb + 1U] << (64U - shift_bits);
        }
        return static_cast<unsigned>(value & 7U);
    };
    const auto whole = octet(target) + (8U * octet(target + 1U));
    if (whole != context.whole) {
        return false;
    }
    for (unsigned index = 0; index < target; ++index) {
        digits[target - 1U - index] = static_cast<std::uint8_t>(octet(index));
    }
    context.cached[slot] = digits;
    context.known[slot] = true;
    return true;
}
} // namespace xor_root_source
#endif
