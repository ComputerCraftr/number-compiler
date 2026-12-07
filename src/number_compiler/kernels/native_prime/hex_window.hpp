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
        for (std::size_t i = 0; i < 15; ++i) {
            p[i] = static_cast<I>(i);
            hi[i] = INF;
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
Box leaf(I p, const A &h, I &zeros) {
    Box box;
    I carry = 0;
    zeros = 0;
    for (int i = 14; i >= 0; --i) {
        int d = i + 1;
        if (d == 1) {
            d = 11;
        } else if (d == 11) {
            d = 1;
        }
        I pd = p * d, fixed = (pd - 1) / 15, r = pd - (15 * fixed);
        auto input = static_cast<std::size_t>(i);
        auto out = static_cast<std::size_t>(r - 1);
        box.p[out] = i;
        I length = h[input], opened = 0;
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
    for (Py_ssize_t i = 0; i < 16; ++i) {
        PyObject *item = PyTuple_GET_ITEM(hist, i);
        if (!PyLong_CheckExact(item)) {
            PyErr_SetString(PyExc_ValueError,
                            "invalid hexadecimal window histogram");
            return nullptr;
        }
        U n = PyLong_AsUnsignedLongLong(item);
        if (PyErr_Occurred() != nullptr) {
            return nullptr;
        }
        if (n > (1ULL << 40U) - width) {
            PyErr_SetString(PyExc_ValueError,
                            "unsupported hexadecimal window width");
            return nullptr;
        }
        width += n;
        if (i != 0) {
            base[static_cast<std::size_t>(i - 1)] = static_cast<I>(n);
        }
    }
    Box action;
    I zeros = 0;
    U work = 0, bits = 0;
    try {
        for (Py_ssize_t j = 0; j < PyTuple_GET_SIZE(labels); ++j) {
            PyObject *item = PyTuple_GET_ITEM(labels, j);
            if (!PyLong_CheckExact(item)) {
                throw Refusal{INVALID};
            }
            U p = PyLong_AsUnsignedLongLong(item);
            if (PyErr_Occurred() != nullptr) {
                return nullptr;
            }
            if (p < 1 || p > 0x7fffffffULL || std::gcd(p, 15ULL) != 1) {
                throw Refusal{INVALID};
            }
            U pb = 0;
            for (U remaining = p; remaining != 0U; remaining >>= 1U) {
                ++pb;
            }
            if (width + 1 > allowance - work) {
                throw Refusal{WORK};
            }
            work += width + 1;
            bits += width * pb;
            A inlet{};
            for (std::size_t i = 0; i < 15; ++i) {
                I value =
                    base[static_cast<std::size_t>(action.p[i])] + action.e[i];
                if (value < 0) {
                    throw Refusal{INVALID};
                }
                inlet[i] = value;
            }
            Box next = leaf(static_cast<I>(p), inlet, zeros);
            compose(action, next);
            width = static_cast<U>(zeros);
            for (std::size_t i = 0; i < 15; ++i) {
                if (base[i] < action.lo[i] ||
                    (action.hi[i] != INF && base[i] > action.hi[i])) {
                    throw Refusal{INVALID};
                }
                I value =
                    base[static_cast<std::size_t>(action.p[i])] + action.e[i];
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
    for (Py_ssize_t i = 1; i < 16; ++i) {
        auto k = static_cast<std::size_t>(i - 1);
        PyObject *item = PyLong_FromLongLong(
            base[static_cast<std::size_t>(action.p[k])] + action.e[k]);
        if (item == nullptr) {
            Py_DECREF(result);
            return nullptr;
        }
        PyTuple_SET_ITEM(result, i, item);
    }
    return Py_BuildValue("(NKK)", result, work, bits);
}
} // namespace hex_window

} // namespace
#endif
