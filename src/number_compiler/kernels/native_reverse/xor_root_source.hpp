#ifndef NUMBER_COMPILER_NATIVE_REVERSE_XOR_ROOT_SOURCE_HPP
#define NUMBER_COMPILER_NATIVE_REVERSE_XOR_ROOT_SOURCE_HPP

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
    unsigned digit_steps{};
    unsigned trial_steps{};
    unsigned limb_ops{};
    unsigned precision{};
    number_compiler::native::Limbs<2> prefix{};
    number_compiler::native::Limbs<2> remainder{};
    std::array<std::uint8_t, xor_rational_query::max_digits> committed{};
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

using Word = number_compiler::native::Limbs<2>;

inline bool multiply_word(const Word &input, std::uint64_t gain, Word &out,
                          unsigned &operations) {
    std::uint64_t carry = 0;
    for (std::size_t index = 0; index < out.size(); ++index) {
        out[index] =
            number_compiler::native::multiply_add(input[index], gain, carry);
        ++operations;
    }
    return carry == 0;
}

inline bool add_small(Word &word, std::uint64_t value, unsigned &operations) {
    std::uint64_t carry = 0;
    word[0] = number_compiler::native::add(word[0], value, carry);
    word[1] = number_compiler::native::add(word[1], 0U, carry);
    operations += 2U;
    return carry == 0;
}

inline bool no_greater(const Word &left, const Word &right) {
    return left[1] < right[1] || (left[1] == right[1] && left[0] <= right[0]);
}

inline bool subtract_word(const Word &left, const Word &right, Word &out,
                          unsigned &operations) {
    std::uint64_t borrow = 0;
    for (std::size_t index = 0; index < out.size(); ++index) {
        out[index] = number_compiler::native::subtract(left[index],
                                                       right[index], borrow);
        ++operations;
    }
    return borrow == 0;
}

// At precision k: p * 64^k = q * prefix^2 + remainder.
// For p,q <= 255 and k <= 32, prefix < 2^100 and remainder < 2^109;
// every scaled remainder and trial cost therefore fits in two limbs.
// limb_ops counts arithmetic primitives; trial_steps separately counts
// each bounded two-limb comparison.
inline bool root_digit(Context &context) {
    Word scaled{};
    if (!multiply_word(context.remainder, 64U, scaled, context.limb_ops)) {
        return false;
    }
    for (unsigned trial = 8U; trial > 0U; --trial) {
        const auto digit = trial - 1U;
        ++context.trial_steps;
        Word polynomial{}, cost{};
        if (!multiply_word(context.prefix, 16ULL * digit, polynomial,
                           context.limb_ops) ||
            !add_small(polynomial, std::uint64_t{digit} * digit,
                       context.limb_ops) ||
            !multiply_word(polynomial, context.denominator, cost,
                           context.limb_ops)) {
            return false;
        }
        if (!no_greater(cost, scaled)) {
            continue;
        }
        Word remainder{}, prefix{};
        if (!subtract_word(scaled, cost, remainder, context.limb_ops) ||
            !multiply_word(context.prefix, 8U, prefix, context.limb_ops) ||
            !add_small(prefix, digit, context.limb_ops)) {
            return false;
        }
        context.prefix = prefix;
        context.remainder = remainder;
        context.committed[context.precision++] =
            static_cast<std::uint8_t>(digit);
        ++context.digit_steps;
        return true;
    }
    return false;
}

inline bool
refine(void *opaque, unsigned target,
       std::array<std::uint8_t, xor_rational_query::max_digits> &digits) {
    auto &context = *static_cast<Context *>(opaque);
    if (target != 8U && target != 16U && target != 32U) {
        return false;
    }
    if (context.precision == 0U) {
        const auto square = context.whole * context.whole * context.denominator;
        if (square > context.numerator) {
            return false;
        }
        context.prefix[0] = context.whole;
        context.remainder[0] = context.numerator - square;
    }
    while (context.precision < target) {
        if (!root_digit(context)) {
            return false;
        }
    }
    digits = context.committed;
    return true;
}

} // namespace xor_root_source
#endif
