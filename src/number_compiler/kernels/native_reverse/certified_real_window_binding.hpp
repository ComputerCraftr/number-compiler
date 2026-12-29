#ifndef NUMBER_COMPILER_CERTIFIED_REAL_WINDOW_BINDING_HPP
#define NUMBER_COMPILER_CERTIFIED_REAL_WINDOW_BINDING_HPP

#include "../native_common/certified_affine_root.hpp"
#include "../native_common/certified_e.hpp"
#include "../native_common/certified_pi.hpp"
#include "checked_radix_window_binding.hpp"
#include <Python.h>
#include <array>
#include <bit>
#include <cstddef>

namespace certified_real_window_binding {
namespace native = number_compiler::native;
constexpr std::size_t field_count = 9;
struct SourceWork {
    unsigned refinements;
    unsigned steps;
    unsigned trials;
    unsigned operations;
    unsigned anchors;
};
inline PyObject *with_work(PyObject *packet, SourceWork counts) {
    const auto [refinements, steps, trials, operations, anchors] = counts;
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
    std::array<PyObject *, field_count> fields{};
    PyObject *compact = nullptr;
    auto &[kind_arg, offset_arg, radicand_arg, divisor_arg, radix_arg,
           exponent_arg, multiplier_arg, width_arg, pairs_arg] = fields;
    if (PyArg_ParseTuple(args, "OOOOOOOOO|O:certified_real_radix_window",
                         &kind_arg, &offset_arg, &radicand_arg, &divisor_arg,
                         &radix_arg, &exponent_arg, &multiplier_arg, &width_arg,
                         &pairs_arg, &compact) == 0) {
        return nullptr;
    }
    if (compact != nullptr && !PyBool_Check(compact)) {
        PyErr_SetString(PyExc_TypeError, "compact window must be bool");
        return nullptr;
    }
    std::array<unsigned long, field_count> value{};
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
    const auto [kind, offset, radicand, divisor, radix, exponent, multiplier,
                width, pairs] = value;
    const checked_radix_window_binding::Geometry<unsigned long> geometry{
        radix,
        multiplier,
        width,
        pairs,
    };
    if (kind > 1U || exponent > native::certified_pi::max_source_digits ||
        !geometry.admitted()) {
        Py_RETURN_NONE;
    }
    if constexpr (std::endian::native != std::endian::little) {
        Py_RETURN_NONE;
    }
    native::certified_e::Digits digits{};
    const auto target = static_cast<unsigned>(exponent);
    if (kind == 0U) {
        if (offset > native::certified_pi::max_source_offset ||
            radicand != 0U || divisor != 1U) {
            Py_RETURN_NONE;
        }
        native::certified_e::Context source{
            static_cast<unsigned>(offset),
            static_cast<unsigned>(radix),
        };
        if (!native::certified_e::refine_exact(&source, target, digits)) {
            Py_RETURN_NONE;
        }
        return with_work(checked_radix_window_binding::emit(
                             source.floors[target], geometry,
                             source.source_cost, &source.stats,
                             compact == Py_True),
                         {
                             source.refinements,
                             source.factorial_steps,
                             0U,
                             source.limb_operations,
                             0U,
                         });
    }
    native::certified_affine_root::Context source{};
    if (!native::certified_affine_root::initialize(
            source, offset, radicand, divisor, static_cast<unsigned>(radix))) {
        Py_RETURN_NONE;
    }
    if (!native::certified_affine_root::refine_exact(&source, target, digits)) {
        Py_RETURN_NONE;
    }
    return with_work(checked_radix_window_binding::emit(
                         source.floors[target], geometry, source.source_cost,
                         &source.stats, compact == Py_True),
                     {
                         source.refinements,
                         source.root.digit_steps,
                         source.root.trial_steps,
                         source.root.limb_ops,
                         source.root.anchor_trials,
                     });
}
} // namespace certified_real_window_binding
#endif
