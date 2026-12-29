#ifndef NUMBER_COMPILER_BACKWARD_RADIX_BINDING_HPP
#define NUMBER_COMPILER_BACKWARD_RADIX_BINDING_HPP

#include "../native_common/backward_radix.hpp"
#include <Python.h>
#include <array>
#include <cstddef>
#include <new>

namespace backward_radix_binding {
namespace source = number_compiler::native::backward_radix;
constexpr std::size_t arity = 5;
inline PyObject *call(PyObject * /*unused*/, PyObject *args) {
    std::array<PyObject *, arity> fields{};
    if (PyArg_ParseTuple(args, "OOOOO:backward_radix_band", fields.data(),
                         &fields[1], &fields[2], &fields[3], &fields[4]) == 0) {
        return nullptr;
    }
    std::array<unsigned long long, arity> value{};
    for (std::size_t index = 0; index < value.size(); ++index) {
        if (PyLong_CheckExact(fields[index]) == 0) {
            PyErr_SetString(PyExc_TypeError,
                            "backward radix inputs must be exact integers");
            return nullptr;
        }
        value[index] = PyLong_AsUnsignedLongLong(fields[index]);
        if (PyErr_Occurred() != nullptr) {
            return nullptr;
        }
    }
    if (value[1] > source::max_denominator || value[2] > source::max_radix ||
        value[3] > source::max_start || value[4] > source::max_digits) {
        Py_RETURN_NONE;
    }
    try {
        source::Band result;
        if (!source::issue(value[0], value[1], static_cast<unsigned>(value[2]),
                           value[3], static_cast<unsigned>(value[4]), result)) {
            Py_RETURN_NONE;
        }
        const auto *data =
            result.digits.empty()
                ? ""
                : reinterpret_cast<const char *>(result.digits.data());
        return Py_BuildValue(
            "(y#KKKIII)", data, static_cast<Py_ssize_t>(result.digits.size()),
            static_cast<unsigned long long>(result.initial),
            static_cast<unsigned long long>(result.final),
            static_cast<unsigned long long>(result.inverse),
            result.euclid_steps, result.power_products, result.digit_steps);
    } catch (const std::bad_alloc &) {
        return PyErr_NoMemory();
    }
}
} // namespace backward_radix_binding
#endif
