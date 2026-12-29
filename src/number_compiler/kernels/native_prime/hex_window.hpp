#ifndef NUMBER_COMPILER_NATIVE_PRIME_HEX_WINDOW_HPP
#define NUMBER_COMPILER_NATIVE_PRIME_HEX_WINDOW_HPP

#include "prime_context.hpp"
#include <Python.h>
#include <algorithm>
#include <array>
#include <cstddef>
#include <numeric>

namespace {
// A bounded finite source window. The box acts on 15 nonzero bins; physical
// zero counts are carried separately because zeros disappear at the next sort.
namespace hex_window {
using I = long long;
constexpr int radix = 16;
constexpr int bins = radix - 1;
constexpr int exchanged_digit = 11;
constexpr Py_ssize_t max_labels = 64;
constexpr U max_width = 1ULL << 40U;
constexpr U max_multiplier = 0x7fffffffULL;
using A = std::array<I, bins>;
constexpr I INF = -1;
struct Box {
    A p{}, e{}, lo{}, hi{};
    Box() {
        for (std::size_t index = 0; index < bins; ++index) {
            p[index] = static_cast<I>(index);
            hi[index] = INF;
        }
    }
};
void compose(Box &first, const Box &second) {
    Box result;
    for (std::size_t index = 0; index < bins; ++index) {
        auto target = static_cast<std::size_t>(first.p[index]);
        result.lo[target] =
            std::max(first.lo[target], second.lo[index] - first.e[index]);
        result.hi[target] = first.hi[target];
        if (second.hi[index] != INF) {
            I upper = second.hi[index] - first.e[index];
            if (upper < 0) {
                throw Refusal{INVALID};
            }
            result.hi[target] = result.hi[target] == INF
                                    ? upper
                                    : std::min(result.hi[target], upper);
        }
        result.p[index] = first.p[static_cast<std::size_t>(second.p[index])];
        result.e[index] = first.e[static_cast<std::size_t>(second.p[index])] +
                          second.e[index];
    }
    first = result;
}
Box leaf(I multiplier, const A &histogram, I &zeros) {
    Box box;
    I carry = 0;
    zeros = 0;
    for (int index = bins - 1; index >= 0; --index) {
        int input_digit = index + 1;
        if (input_digit == 1) {
            input_digit = exchanged_digit;
        } else if (input_digit == exchanged_digit) {
            input_digit = 1;
        }
        const I pd = multiplier * input_digit;
        const I fixed = (pd - 1) / bins;
        const I residue = pd - (bins * fixed);
        auto input = static_cast<std::size_t>(index);
        auto out = static_cast<std::size_t>(residue - 1);
        box.p[out] = index;
        const I length = histogram[input];
        I opened = 0;
        while (opened < length && carry != fixed) {
            I value = pd + carry;
            carry = value / radix;
            I digit = value % radix;
            if (digit != 0) {
                ++box.e[static_cast<std::size_t>(digit - 1)];
            } else {
                ++zeros;
            }
            --box.e[out];
            ++opened;
        }
        box.lo[input] = opened;
        if (carry != fixed) {
            box.hi[input] = length;
        }
    }
    while (carry != 0) {
        I digit = carry % radix;
        carry /= radix;
        if (digit != 0) {
            ++box.e[static_cast<std::size_t>(digit - 1)];
        } else {
            ++zeros;
        }
    }
    return box;
}
bool read_histogram(PyObject *hist, A &base, U &width) {

    for (Py_ssize_t index = 0; index < radix; ++index) {
        PyObject *item = PyTuple_GET_ITEM(hist, index);
        if (!PyLong_CheckExact(item)) {
            PyErr_SetString(PyExc_ValueError,
                            "invalid hexadecimal window histogram");
            return false;
        }
        U count = PyLong_AsUnsignedLongLong(item);
        if (PyErr_Occurred() != nullptr) {
            return false;
        }
        if (count > max_width - width) {
            PyErr_SetString(PyExc_ValueError,
                            "unsupported hexadecimal window width");
            return false;
        }
        width += count;
        if (index != 0) {
            base[static_cast<std::size_t>(index - 1)] = static_cast<I>(count);
        }
    }
    return true;
}
struct BoxStep {
    U multiplier;
    I &zeros;
};
U advance_box(Box &action, const A &base, BoxStep step) {
    auto [multiplier, zeros] = step;
    A inlet{};
    for (std::size_t index = 0; index < bins; ++index) {
        I value =
            base[static_cast<std::size_t>(action.p[index])] + action.e[index];
        if (value < 0) {
            throw Refusal{INVALID};
        }
        inlet[index] = value;
    }
    Box next = leaf(static_cast<I>(multiplier), inlet, zeros);
    compose(action, next);
    U width = static_cast<U>(zeros);
    for (std::size_t index = 0; index < bins; ++index) {
        if (base[index] < action.lo[index] ||
            (action.hi[index] != INF && base[index] > action.hi[index])) {
            throw Refusal{INVALID};
        }
        I value =
            base[static_cast<std::size_t>(action.p[index])] + action.e[index];
        if (value < 0) {
            throw Refusal{INVALID};
        }
        width += static_cast<U>(value);
    }
    return width;
}
struct Totals {
    I zeros;
    U work;
    U bits;
};
PyObject *emit_histogram(const A &base, const Box &action, Totals totals) {
    const auto [zeros, work, bits] = totals;
    PyObject *result = PyTuple_New(radix);
    if (result == nullptr) {
        return nullptr;
    }
    PyObject *zero = PyLong_FromLongLong(zeros);
    if (zero == nullptr) {
        Py_DECREF(result);
        return nullptr;
    }
    PyTuple_SET_ITEM(result, 0, zero);
    for (Py_ssize_t index = 1; index < radix; ++index) {
        auto slot = static_cast<std::size_t>(index - 1);
        PyObject *item = PyLong_FromLongLong(
            base[static_cast<std::size_t>(action.p[slot])] + action.e[slot]);
        if (item == nullptr) {
            Py_DECREF(result);
            return nullptr;
        }
        PyTuple_SET_ITEM(result, index, item);
    }
    return Py_BuildValue("(NKK)", result, work, bits);
}
PyObject *packet(PyObject * /*unused*/, PyObject *args) {
    PyObject *labels;
    PyObject *hist;
    U allowance;
    if (PyArg_ParseTuple(args, "OOK", &labels, &hist, &allowance) == 0) {
        return nullptr;
    }
    if (!PyTuple_CheckExact(labels) || !PyTuple_CheckExact(hist) ||
        PyTuple_GET_SIZE(labels) < 1 || PyTuple_GET_SIZE(labels) > max_labels ||
        PyTuple_GET_SIZE(hist) != radix) {
        PyErr_SetString(PyExc_ValueError, "invalid hexadecimal window packet");
        return nullptr;
    }
    A base{};
    U width = 0;
    if (!read_histogram(hist, base, width)) {
        return nullptr;
    }
    Box action;
    I zeros = 0;
    U work = 0;
    U bits = 0;
    try {
        for (Py_ssize_t position = 0; position < PyTuple_GET_SIZE(labels);
             ++position) {
            PyObject *item = PyTuple_GET_ITEM(labels, position);
            if (!PyLong_CheckExact(item)) {
                throw Refusal{INVALID};
            }
            U multiplier = PyLong_AsUnsignedLongLong(item);
            if (PyErr_Occurred() != nullptr) {
                return nullptr;
            }
            if (multiplier < 1 || multiplier > max_multiplier ||
                std::gcd(multiplier, static_cast<U>(bins)) != 1) {
                throw Refusal{INVALID};
            }
            U pb = 0;
            for (U remaining = multiplier; remaining != 0U; remaining >>= 1U) {
                ++pb;
            }
            if (width + 1 > allowance - work) {
                throw Refusal{WORK};
            }
            work += width + 1;
            bits += width * pb;
            width = advance_box(action, base, {multiplier, zeros});
        }
    } catch (const Refusal &error) {
        if (error.status == WORK) {
            return Py_BuildValue("(OKK)", Py_None, work, bits);
        }
        PyErr_SetString(PyExc_NotImplementedError,
                        "hexadecimal window guard not admitted");
        return nullptr;
    }
    return emit_histogram(base, action, {zeros, work, bits});
}
} // namespace hex_window

} // namespace
#endif
