#ifndef NUMBER_COMPILER_NATIVE_REVERSE_XOR_ROOT_BINDING_HPP
#define NUMBER_COMPILER_NATIVE_REVERSE_XOR_ROOT_BINDING_HPP

#include "xor_rational_query.hpp"
#include "xor_root_source.hpp"
#include <Python.h>
#include <array>
#include <cstddef>
#include <exception>

namespace xor_root_binding {
template <auto build_bands, auto translate_error>
inline PyObject *call(PyObject * /*unused*/, PyObject *args) {
    std::array<PyObject *, 7> fields{};
    if (PyArg_ParseTuple(args, "OOOOOOO:xor_root_query_action", fields.data(),
                         &fields[1], &fields[2], &fields[3], &fields[4],
                         &fields[5], &fields[6]) == 0) {
        return nullptr;
    }
    std::array<unsigned long, 6> values{};
    for (std::size_t index = 0; index < values.size(); ++index) {
        if (PyLong_CheckExact(fields[index]) == 0) {
            PyErr_SetString(PyExc_TypeError,
                            "root query requires exact integers");
            return nullptr;
        }
        values[index] = PyLong_AsUnsignedLong(fields[index]);
        if (PyErr_Occurred() != nullptr) {
            return nullptr;
        }
    }
    if (values[0] == 0 || values[0] > 255 || values[1] == 0 ||
        values[1] > 255 || values[2] == 0 || values[2] > 20 || values[3] == 0 ||
        values[3] > 24 || values[4] == 0 || values[4] > 512 ||
        (values[5] != 2 && values[5] != 3) ||
        PyCFunction_CheckExact(fields[6]) == 0) {
        Py_RETURN_NONE;
    }
    PyObject *math = PyDict_GetItemString(PyImport_GetModuleDict(), "math");
    if (math == nullptr || PyModule_CheckExact(math) == 0 ||
        PyDict_GetItemString(PyModule_GetDict(math), "isqrt") != fields[6]) {
        Py_RETURN_NONE;
    }
    xor_root_source::Owned method_name(
        PyObject_GetAttrString(fields[6], "__name__"));
    xor_root_source::Owned module_name(
        PyObject_GetAttrString(fields[6], "__module__"));
    if (method_name.value == nullptr || module_name.value == nullptr) {
        return nullptr;
    }
    if (PyUnicode_CheckExact(method_name.value) == 0 ||
        PyUnicode_CheckExact(module_name.value) == 0 ||
        PyUnicode_CompareWithASCIIString(method_name.value, "isqrt") != 0 ||
        (PyUnicode_CompareWithASCIIString(module_name.value, "math") != 0 &&
         PyUnicode_CompareWithASCIIString(module_name.value, "math.integer") !=
             0)) {
        Py_RETURN_NONE;
    }
    xor_root_source::Context context{
        static_cast<unsigned>(values[0]),
        static_cast<unsigned>(values[1]),
        0U,
    };
    unsigned p_root = 0, q_root = 0, whole = 0;
    if (!xor_root_source::small_sqrt(context, context.numerator, p_root) ||
        !xor_root_source::small_sqrt(context, context.denominator, q_root)) {
        if (PyErr_Occurred() != nullptr) {
            return nullptr;
        }
        Py_RETURN_NONE;
    }
    if (p_root * p_root == context.numerator &&
        q_root * q_root == context.denominator) {
        Py_RETURN_NONE;
    }
    ++context.native_divisions;
    if (q_root * q_root == context.denominator) {
        whole = p_root / q_root;
    } else if (!xor_root_source::small_sqrt(
                   context, context.numerator / context.denominator, whole)) {
        if (PyErr_Occurred() != nullptr) {
            return nullptr;
        }
        Py_RETURN_NONE;
    }
    context.whole = whole;
    xor_rational_query::Proposal proposal;
    try {
        if (!xor_rational_query::issue_root(
                context.numerator, context.denominator, whole,
                static_cast<unsigned>(values[2]),
                static_cast<unsigned>(values[3]),
                static_cast<unsigned>(values[4]),
                static_cast<unsigned>(values[5]), xor_root_source::refine,
                &context, proposal)) {
            if (PyErr_Occurred() != nullptr) {
                return nullptr;
            }
            Py_RETURN_NONE;
        }
        PyObject *bands = build_bands(proposal);
        if (bands == nullptr) {
            return nullptr;
        }
        return Py_BuildValue("(NIIIIIIIIIIIIIII)", bands, proposal.synchronized,
                             proposal.source_digits, proposal.selected_actions,
                             proposal.integer_digits, whole, context.calls,
                             context.shifts, context.divisions, p_root, q_root,
                             context.native_divisions, context.digit_steps,
                             context.trial_steps, context.limb_ops,
                             context.anchor_trials);
    } catch (...) {
        translate_error(std::current_exception());
        return nullptr;
    }
}

} // namespace xor_root_binding
#endif
