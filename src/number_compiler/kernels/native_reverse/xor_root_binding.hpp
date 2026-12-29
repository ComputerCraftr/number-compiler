#ifndef NUMBER_COMPILER_NATIVE_REVERSE_XOR_ROOT_BINDING_HPP
#define NUMBER_COMPILER_NATIVE_REVERSE_XOR_ROOT_BINDING_HPP

#include "xor_rational_query.hpp"
#include "xor_root_source.hpp"
#include <Python.h>
#include <array>
#include <cstddef>
#include <cstdint>
#include <exception>

namespace xor_root_binding {
constexpr std::size_t kFieldCount = 7;
constexpr std::size_t kNumericFields = 6;
constexpr std::size_t kMethodField = 6;
constexpr std::size_t kMultiplierField = 5;
constexpr unsigned long kMaximumRadicand = 255;
constexpr unsigned long kMaximumHigh = 20;
constexpr unsigned long kMaximumFraction = 24;
constexpr unsigned long kMaximumWork = 512;
enum class MethodCheck : std::uint8_t { valid, invalid, error };
inline MethodCheck check_isqrt(PyObject *method) {
    PyObject *math = PyDict_GetItemString(PyImport_GetModuleDict(), "math");
    if (math == nullptr || PyModule_CheckExact(math) == 0 ||
        PyDict_GetItemString(PyModule_GetDict(math), "isqrt") != method) {
        return MethodCheck::invalid;
    }
    xor_root_source::Owned method_name(
        PyObject_GetAttrString(method, "__name__"));
    xor_root_source::Owned module_name(
        PyObject_GetAttrString(method, "__module__"));
    if (method_name.value == nullptr || module_name.value == nullptr) {
        return MethodCheck::error;
    }
    if (PyUnicode_CheckExact(method_name.value) == 0 ||
        PyUnicode_CheckExact(module_name.value) == 0 ||
        PyUnicode_CompareWithASCIIString(method_name.value, "isqrt") != 0 ||
        (PyUnicode_CompareWithASCIIString(module_name.value, "math") != 0 &&
         PyUnicode_CompareWithASCIIString(module_name.value, "math.integer") !=
             0)) {
        return MethodCheck::invalid;
    }
    return MethodCheck::valid;
}
inline bool read_numbers(const std::array<PyObject *, kFieldCount> &fields,
                         std::array<unsigned long, kNumericFields> &values) {
    for (std::size_t index = 0; index < values.size(); ++index) {
        if (PyLong_CheckExact(fields[index]) == 0) {
            PyErr_SetString(PyExc_TypeError,
                            "root query requires exact integers");
            return false;
        }
        values[index] = PyLong_AsUnsignedLong(fields[index]);
        if (PyErr_Occurred() != nullptr) {
            return false;
        }
    }
    return true;
}
template <auto build_bands, auto translate_error>
inline PyObject *call(PyObject * /*unused*/, PyObject *args) {
    std::array<PyObject *, kFieldCount> fields{};
    if (PyArg_ParseTuple(args, "OOOOOOO:xor_root_query_action", fields.data(),
                         &fields[1], &fields[2], &fields[3], &fields[4],
                         &fields[kMultiplierField],
                         &fields[kMethodField]) == 0) {
        return nullptr;
    }
    std::array<unsigned long, kNumericFields> values{};
    if (!read_numbers(fields, values)) {
        return nullptr;
    }
    if (values[0] == 0 || values[0] > kMaximumRadicand || values[1] == 0 ||
        values[1] > kMaximumRadicand || values[2] == 0 ||
        values[2] > kMaximumHigh || values[3] == 0 ||
        values[3] > kMaximumFraction || values[4] == 0 ||
        values[4] > kMaximumWork ||
        (values[kMultiplierField] != 2 && values[kMultiplierField] != 3) ||
        PyCFunction_CheckExact(fields[kMethodField]) == 0) {
        Py_RETURN_NONE;
    }
    const auto method = check_isqrt(fields[kMethodField]);
    if (method == MethodCheck::error) {
        return nullptr;
    }
    if (method == MethodCheck::invalid) {
        Py_RETURN_NONE;
    }
    xor_root_source::Context context{
        static_cast<unsigned>(values[0]),
        static_cast<unsigned>(values[1]),
        0U,
    };
    unsigned p_root = 0;
    unsigned q_root = 0;
    unsigned whole = 0;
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
                static_cast<unsigned>(values[kMultiplierField]),
                xor_root_source::refine, &context, proposal)) {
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
