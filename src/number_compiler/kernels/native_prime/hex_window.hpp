#ifndef NUMBER_COMPILER_NATIVE_PRIME_HEX_WINDOW_HPP
#define NUMBER_COMPILER_NATIVE_PRIME_HEX_WINDOW_HPP

#include "prime_context.hpp"
#include <Python.h> // IWYU pragma: keep
#include <patchlevel.h>
#include <tupleobject.h>
#if PY_VERSION_HEX >= 0x030e0000
#include <refcount.h>
#endif
#include <algorithm>
#include <array>
#include <cstddef>
#include <numeric>

namespace {
// A bounded finite source window. The box acts on 15 nonzero bins; physical
// zero counts are carried separately because zeros disappear at the next sort.
namespace hex_window {
using I = long long;
using A = std::array<I, 15>;
constexpr I INF = -1;
struct Box {
    A p{}, e{}, lo{}, hi{};
    Box() {
        for (std::size_t index = 0; index < 15; ++index) {
            p[index] = static_cast<I>(index);
            hi[index] = INF;
        }
    }
};
void compose(Box &first, const Box &second) {
    Box result;
    for (std::size_t index = 0; index < 15; ++index) {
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
    for (int index = 14; index >= 0; --index) {
        int input_digit = index + 1;
        if (input_digit == 1) {
            input_digit = 11;
        } else if (input_digit == 11) {
            input_digit = 1;
        }
        I pd = multiplier * input_digit, fixed = (pd - 1) / 15,
          residue = pd - (15 * fixed);
        auto input = static_cast<std::size_t>(index);
        auto out = static_cast<std::size_t>(residue - 1);
        box.p[out] = index;
        I length = histogram[input], opened = 0;
        while (opened < length && carry != fixed) {
            I value = pd + carry;
            carry = value / 16;
            I digit = value % 16;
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
        I digit = carry % 16;
        carry /= 16;
        if (digit != 0) {
            ++box.e[static_cast<std::size_t>(digit - 1)];
        } else {
            ++zeros;
        }
    }
    return box;
}
PyObject *packet(PyObject * /*unused*/, PyObject *args) {
    PyObject *labels, *hist;
    U allowance;
    if (PyArg_ParseTuple(args, "OOK", &labels, &hist, &allowance) == 0) {
        return nullptr;
    }
    if (!PyTuple_CheckExact(labels) || !PyTuple_CheckExact(hist) ||
        PyTuple_GET_SIZE(labels) < 1 || PyTuple_GET_SIZE(labels) > 64 ||
        PyTuple_GET_SIZE(hist) != 16) {
        PyErr_SetString(PyExc_ValueError, "invalid hexadecimal window packet");
        return nullptr;
    }
    A base{};
    U width = 0;
    for (Py_ssize_t index = 0; index < 16; ++index) {
        PyObject *item = PyTuple_GET_ITEM(hist, index);
        if (!PyLong_CheckExact(item)) {
            PyErr_SetString(PyExc_ValueError,
                            "invalid hexadecimal window histogram");
            return nullptr;
        }
        U count = PyLong_AsUnsignedLongLong(item);
        if (PyErr_Occurred() != nullptr) {
            return nullptr;
        }
        if (count > (1ULL << 40U) - width) {
            PyErr_SetString(PyExc_ValueError,
                            "unsupported hexadecimal window width");
            return nullptr;
        }
        width += count;
        if (index != 0) {
            base[static_cast<std::size_t>(index - 1)] = static_cast<I>(count);
        }
    }
    Box action;
    I zeros = 0;
    U work = 0, bits = 0;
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
            if (multiplier < 1 || multiplier > 0x7fffffffULL ||
                std::gcd(multiplier, 15ULL) != 1) {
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
            A inlet{};
            for (std::size_t index = 0; index < 15; ++index) {
                I value = base[static_cast<std::size_t>(action.p[index])] +
                          action.e[index];
                if (value < 0) {
                    throw Refusal{INVALID};
                }
                inlet[index] = value;
            }
            Box next = leaf(static_cast<I>(multiplier), inlet, zeros);
            compose(action, next);
            width = static_cast<U>(zeros);
            for (std::size_t index = 0; index < 15; ++index) {
                if (base[index] < action.lo[index] ||
                    (action.hi[index] != INF &&
                     base[index] > action.hi[index])) {
                    throw Refusal{INVALID};
                }
                I value = base[static_cast<std::size_t>(action.p[index])] +
                          action.e[index];
                if (value < 0) {
                    throw Refusal{INVALID};
                }
                width += static_cast<U>(value);
            }
        }
    } catch (const Refusal &error) {
        if (error.status == WORK) {
            return Py_BuildValue("(OKK)", Py_None, work, bits);
        }
        PyErr_SetString(PyExc_NotImplementedError,
                        "hexadecimal window guard not admitted");
        return nullptr;
    }
    PyObject *result = PyTuple_New(16);
    if (result == nullptr) {
        return nullptr;
    }
    PyObject *zero = PyLong_FromLongLong(zeros);
    if (zero == nullptr) {
        Py_DECREF(result);
        return nullptr;
    }
    PyTuple_SET_ITEM(result, 0, zero);
    for (Py_ssize_t index = 1; index < 16; ++index) {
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
} // namespace hex_window

} // namespace
#endif
