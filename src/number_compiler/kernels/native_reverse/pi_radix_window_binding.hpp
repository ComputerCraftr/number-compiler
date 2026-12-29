#ifndef NUMBER_COMPILER_PI_RADIX_WINDOW_BINDING_HPP
#define NUMBER_COMPILER_PI_RADIX_WINDOW_BINDING_HPP

#include "../native_common/certified_pi.hpp"
#include "checked_radix_window_binding.hpp"
#include <Python.h>
#include <array>
#include <bit>
#include <cstddef>

namespace pi_radix_window_binding {
inline PyObject *call(PyObject * /*unused*/, PyObject *args) {
    constexpr std::size_t field_count = 6;
    std::array<PyObject *, field_count> fields{};
    PyObject *compact = nullptr;
    if (PyArg_ParseTuple(args, "OOOOO|OO:pi_radix_window", fields.data(),
                         &fields[1], &fields[2], &fields[3], &fields[4],
                         &fields.back(), &compact) == 0) {
        return nullptr;
    }
    if (compact != nullptr && !PyBool_Check(compact)) {
        PyErr_SetString(PyExc_TypeError, "compact window must be bool");
        return nullptr;
    }
    std::array<unsigned long, field_count> values{0, 0, 0, 0, 0, 1};
    for (std::size_t index = 0; index < fields.size(); ++index) {
        if (fields[index] == nullptr) {
            continue;
        }
        if (PyLong_CheckExact(fields[index]) == 0) {
            PyErr_SetString(PyExc_TypeError,
                            "pi window requires exact integers");
            return nullptr;
        }
        values[index] = PyLong_AsUnsignedLong(fields[index]);
        if (PyErr_Occurred() != nullptr) {
            return nullptr;
        }
    }
    const auto offset = values[0];
    const auto radix = values[1];
    const auto exponent = values[2];
    const auto multiplier = values[3];
    const auto width = values[4];
    const auto steps = values.back();
    const checked_radix_window_binding::Geometry<unsigned long> geometry{
        radix,
        multiplier,
        width,
        steps,
    };
    if (offset > number_compiler::native::certified_pi::max_source_offset ||
        exponent > number_compiler::native::certified_pi::max_source_digits ||
        !geometry.admitted()) {
        Py_RETURN_NONE;
    }
    if constexpr (std::endian::native != std::endian::little) {
        Py_RETURN_NONE;
    }
    number_compiler::native::certified_pi::Word word{};
    number_compiler::native::certified_pi::Stats stats{};
    unsigned cost = 0;
    if (!number_compiler::native::certified_pi::floor(
            static_cast<unsigned>(offset), static_cast<unsigned>(radix),
            static_cast<unsigned>(exponent), word, cost, stats)) {
        Py_RETURN_NONE;
    }
    return checked_radix_window_binding::emit(word, geometry, cost, &stats,
                                              compact == Py_True);
}
} // namespace pi_radix_window_binding
#endif
