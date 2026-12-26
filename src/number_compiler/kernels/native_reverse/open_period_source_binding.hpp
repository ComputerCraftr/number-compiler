#ifndef NUMBER_COMPILER_OPEN_PERIOD_SOURCE_BINDING_HPP
#define NUMBER_COMPILER_OPEN_PERIOD_SOURCE_BINDING_HPP

#include "packed_even_h.hpp"
#include <Python.h>
#include <cstdint>
#include <new>
#include <string>

namespace open_period_source_binding {
// This is a proposal only. The caller authenticates source, first return,
// ordered seam and field, and owns the resource and fallback policy.
inline PyObject *call(PyObject * /*unused*/, PyObject *args) {
    PyObject *values[5] = {nullptr, nullptr, nullptr, nullptr, nullptr};
    if (PyArg_ParseTuple(args, "OOOOO:open_period_source", &values[0],
                         &values[1], &values[2], &values[3], &values[4]) == 0) {
        return nullptr;
    }
    std::uint64_t v[5] = {};
    for (int i = 0; i < 5; ++i) {
        if (PyLong_CheckExact(values[i]) == 0) {
            PyErr_SetString(PyExc_TypeError,
                            "open period needs exact integers");
            return nullptr;
        }
        v[i] = PyLong_AsUnsignedLongLong(values[i]);
        if (PyErr_Occurred() != nullptr) {
            return nullptr;
        }
    }
    const auto numerator = v[0], denominator = v[1], radix = v[2];
    const auto multiplier = v[3], limit = v[4];
    const bool supported =
        (radix == 6 && (multiplier == 2 || multiplier == 3)) ||
        (radix == 10 && multiplier == 5) || (radix == 14 && multiplier == 2);
    if (!supported || numerator == 0 || numerator >= denominator ||
        denominator >= (std::uint64_t{1} << 56) || limit < 128 || limit > 512) {
        PyErr_SetString(PyExc_ValueError,
                        "invalid open period source geometry");
        return nullptr;
    }
    try {
        std::string digits;
        digits.reserve(static_cast<std::size_t>(limit));
        auto remainder = numerator;
        do {
            const auto next = remainder * radix;
            digits.push_back(static_cast<char>(next / denominator));
            remainder = next % denominator;
            if (remainder == 0 || digits.size() == limit) {
                if (remainder != numerator) {
                    Py_RETURN_NONE;
                }
            }
        } while (remainder != numerator && digits.size() < limit);
        if (digits.size() < 128 || remainder != numerator) {
            Py_RETURN_NONE;
        }
        const auto base = static_cast<int>(radix);
        const auto mul = static_cast<int>(multiplier);
        const auto digit = [&](std::size_t index) {
            return static_cast<int>(static_cast<unsigned char>(digits[index]));
        };
        std::string output;
        output.reserve(digits.size() + 1);
        for (std::size_t index = 0; index < digits.size(); ++index) {
            const int left = index == 0 ? 0 : digit(index - 1);
            const int middle = digit(index);
            const int right = digit((index + 1) % digits.size());
            const auto pair = reflected_multiply::packed_even_h::pair(
                left + base * middle, right, base, mul);
            output.push_back(static_cast<char>(pair.cell % base));
        }
        const auto wrap = reflected_multiply::packed_even_h::pair(
            digit(digits.size() - 1) + base * digit(0), digit(1), base, mul);
        output.push_back(static_cast<char>(wrap.cell % base));
        return Py_BuildValue(
            "y#y#", digits.data(), static_cast<Py_ssize_t>(digits.size()),
            output.data(), static_cast<Py_ssize_t>(output.size()));
    } catch (const std::bad_alloc &) {
        return PyErr_NoMemory();
    }
}
} // namespace open_period_source_binding
#endif
