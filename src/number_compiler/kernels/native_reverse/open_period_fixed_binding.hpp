#ifndef NUMBER_COMPILER_OPEN_PERIOD_FIXED_BINDING_HPP
#define NUMBER_COMPILER_OPEN_PERIOD_FIXED_BINDING_HPP

#include "open_period_fixed.hpp"
#include <Python.h>

namespace open_period_fixed_binding {
// Python values are exact integers; conversion rejects negative and overflow.
inline PyObject *call(PyObject * /*unused*/, PyObject *args) {
    PyObject *numerator_obj = nullptr;
    PyObject *denominator_obj = nullptr;
    PyObject *radix_obj = nullptr;
    PyObject *multiplier_obj = nullptr;
    if (PyArg_ParseTuple(args, "OOOO:open_period_fixed_point", &numerator_obj,
                         &denominator_obj, &radix_obj, &multiplier_obj) == 0) {
        return nullptr;
    }
    if (PyLong_CheckExact(numerator_obj) == 0 ||
        PyLong_CheckExact(denominator_obj) == 0 ||
        PyLong_CheckExact(radix_obj) == 0 ||
        PyLong_CheckExact(multiplier_obj) == 0) {
        PyErr_SetString(PyExc_TypeError,
                        "fixed period requires exact integers");
        return nullptr;
    }
    const auto numerator = PyLong_AsUnsignedLongLong(numerator_obj);
    if (PyErr_Occurred() != nullptr) {
        return nullptr;
    }
    const auto denominator = PyLong_AsUnsignedLongLong(denominator_obj);
    if (PyErr_Occurred() != nullptr) {
        return nullptr;
    }
    const auto radix = PyLong_AsUnsignedLongLong(radix_obj);
    if (PyErr_Occurred() != nullptr) {
        return nullptr;
    }
    const auto multiplier = PyLong_AsUnsignedLongLong(multiplier_obj);
    if (PyErr_Occurred() != nullptr) {
        return nullptr;
    }
    const bool supported =
        (radix == 6 && (multiplier == 2 || multiplier == 3)) ||
        (radix == 10 && multiplier == 5) || (radix == 14 && multiplier == 2);
    if (!supported) {
        PyErr_SetString(PyExc_ValueError, "unsupported open-period family");
        return nullptr;
    }
    const auto result = open_period_fixed::check(
        numerator, denominator, static_cast<unsigned>(radix),
        static_cast<unsigned>(multiplier));
    return Py_BuildValue("(OIIII)", result.closed ? Py_True : Py_False,
                         result.source_digits, 0U, 0U, 0U);
}
} // namespace open_period_fixed_binding
#endif
