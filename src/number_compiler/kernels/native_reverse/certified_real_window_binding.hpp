#ifndef NUMBER_COMPILER_CERTIFIED_REAL_WINDOW_BINDING_HPP
#define NUMBER_COMPILER_CERTIFIED_REAL_WINDOW_BINDING_HPP

#include "../native_common/certified_affine_root.hpp"
#include "../native_common/certified_e.hpp"
#include "checked_radix_window_binding.hpp"
#include <Python.h>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>

namespace certified_real_window_binding {
inline PyObject *with_work(PyObject *packet, unsigned refinements,
                           unsigned steps, unsigned trials, unsigned operations,
                           unsigned anchors) {
    if (packet == nullptr) {
        return nullptr;
    }
    PyObject *work = Py_BuildValue("(IIIII)", refinements, steps, trials,
                                   operations, anchors);
    if (work == nullptr) {
        Py_DECREF(packet);
        return nullptr;
    }
    PyObject *result = PySequence_Concat(packet, work);
    Py_DECREF(work);
    Py_DECREF(packet);
    return result;
}
inline PyObject *call(PyObject * /*unused*/, PyObject *args) {
    std::array<PyObject *, 9> fields{};
    PyObject *compact = nullptr;
    if (PyArg_ParseTuple(args, "OOOOOOOOO|O:certified_real_radix_window",
                         fields.data(), &fields[1], &fields[2], &fields[3],
                         &fields[4], &fields[5], &fields[6], &fields[7],
                         &fields[8], &compact) == 0) {
        return nullptr;
    }
    if (compact != nullptr && !PyBool_Check(compact)) {
        PyErr_SetString(PyExc_TypeError, "compact window must be bool");
        return nullptr;
    }
    std::array<unsigned long, 9> value{};
    for (std::size_t index = 0; index < value.size(); ++index) {
        if (PyLong_CheckExact(fields[index]) == 0) {
            PyErr_SetString(PyExc_TypeError,
                            "real window requires exact integers");
            return nullptr;
        }
        value[index] = PyLong_AsUnsignedLong(fields[index]);
        if (PyErr_Occurred() != nullptr) {
            return nullptr;
        }
    }
    const auto kind = value[0], offset = value[1], radicand = value[2],
               divisor = value[3];
    const auto radix = value[4], exponent = value[5], multiplier = value[6];
    const auto width = value[7], pairs = value[8];
    if (kind > 1U || radix < 4U || radix > 16U || radix % 2U != 0U ||
        exponent > 32U || multiplier < 2U || multiplier > radix ||
        radix % multiplier != 0U || width < 3U || width > 4098U || pairs < 1U ||
        pairs > (width - 1U) / 2U) {
        Py_RETURN_NONE;
    }
    if constexpr (std::endian::native != std::endian::little) {
        Py_RETURN_NONE;
    }
    using namespace number_compiler::native;
    std::array<std::uint8_t, 32> digits{};
    const auto target = static_cast<unsigned>(exponent);
    if (kind == 0U) {
        if (offset > 4095U || radicand != 0U || divisor != 1U) {
            Py_RETURN_NONE;
        }
        certified_e::Context source{
            static_cast<unsigned>(offset),
            static_cast<unsigned>(radix),
        };
        if (!certified_e::refine_exact(&source, target, digits)) {
            Py_RETURN_NONE;
        }
        return with_work(checked_radix_window_binding::emit(
                             source.floors[target], static_cast<long>(radix),
                             static_cast<long>(multiplier),
                             static_cast<long>(width), source.source_cost,
                             &source.stats, static_cast<unsigned>(pairs),
                             compact == Py_True),
                         source.refinements, source.factorial_steps, 0U,
                         source.limb_operations, 0U);
    }
    certified_affine_root::Context source{};
    if (!certified_affine_root::initialize(source, offset, radicand, divisor,
                                           static_cast<unsigned>(radix))) {
        Py_RETURN_NONE;
    }
    if (!certified_affine_root::refine_exact(&source, target, digits)) {
        Py_RETURN_NONE;
    }
    return with_work(
        checked_radix_window_binding::emit(
            source.floors[target], static_cast<long>(radix),
            static_cast<long>(multiplier), static_cast<long>(width),
            source.source_cost, &source.stats, static_cast<unsigned>(pairs),
            compact == Py_True),
        source.refinements, source.root.digit_steps, source.root.trial_steps,
        source.root.limb_ops, source.root.anchor_trials);
}
} // namespace certified_real_window_binding
#endif
