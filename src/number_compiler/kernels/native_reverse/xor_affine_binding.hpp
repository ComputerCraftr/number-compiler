#ifndef NUMBER_COMPILER_NATIVE_REVERSE_XOR_AFFINE_BINDING_HPP
#define NUMBER_COMPILER_NATIVE_REVERSE_XOR_AFFINE_BINDING_HPP

#include "../native_common/certified_affine_root.hpp"
#include "xor_rational_query.hpp"
#include <Python.h>
#include <array>
#include <cstddef>
#include <cstdint>
#include <exception>

namespace xor_affine_binding {
namespace affine_root = number_compiler::native::certified_affine_root;
constexpr std::size_t kFieldCount = 7;
constexpr std::size_t kWorkField = 5;
constexpr std::size_t kMultiplierField = 6;
constexpr unsigned long kMaximumHigh = 20U;
constexpr unsigned long kMaximumFraction = 24U;
constexpr unsigned long kMinimumWork = 8U;
constexpr unsigned long kMaximumWork = 512U;
template <auto build_bands, auto translate_error>
PyObject *call(PyObject * /*unused*/, PyObject *args) {
    std::array<PyObject *, kFieldCount> fields{};
    if (PyArg_ParseTuple(args, "OOOOOOO:xor_affine_query_action", fields.data(),
                         &fields[1], &fields[2], &fields[3], &fields[4],
                         &fields[kWorkField], &fields[kMultiplierField]) == 0) {
        return nullptr;
    }
    std::array<unsigned long, kFieldCount> values{};
    for (std::size_t index = 0; index < values.size(); ++index) {
        if (PyLong_CheckExact(fields[index]) == 0) {
            PyErr_SetString(PyExc_TypeError,
                            "affine query requires exact integers");
            return nullptr;
        }
        values[index] = PyLong_AsUnsignedLong(fields[index]);
        if (PyErr_Occurred() != nullptr) {
            return nullptr;
        }
    }
    const auto offset = values[0];
    const auto radicand = values[1];
    const auto divisor = values[2];
    if (values[3] == 0U || values[3] > kMaximumHigh || values[4] == 0U ||
        values[4] > kMaximumFraction || values[kWorkField] < kMinimumWork ||
        values[kWorkField] > kMaximumWork ||
        (values[kMultiplierField] != 2U && values[kMultiplierField] != 3U)) {
        Py_RETURN_NONE;
    }
    affine_root::Context context{};
    if (!affine_root::initialize(context, offset, radicand, divisor,
                                 kMinimumWork)) {
        Py_RETURN_NONE;
    }
    const auto whole = context.whole;
    std::array<std::uint8_t, xor_rational_query::max_digits> digits{};
    if (!affine_root::refine(&context, 0U, digits)) {
        Py_RETURN_NONE;
    }
    xor_rational_query::Source source(xor_rational_query::ExternalInput{
        static_cast<unsigned>(values[kMultiplierField]),
        whole,
        affine_root::refine,
        &context,
        context.source_cost,
        affine_root::cost,
    });
    xor_rational_query::Proposal proposal;
    try {
        if (!xor_rational_query::issue_source(
                source,
                {
                    static_cast<unsigned>(values[3]),
                    static_cast<unsigned>(values[4]),
                    static_cast<unsigned>(values[kWorkField]),
                    static_cast<unsigned>(values[kMultiplierField]),
                },
                proposal)) {
            Py_RETURN_NONE;
        }
        PyObject *bands = build_bands(proposal);
        if (bands == nullptr) {
            return nullptr;
        }
        return Py_BuildValue("(NIIIIIIIIIIII)", bands, proposal.synchronized,
                             proposal.source_digits, proposal.selected_actions,
                             proposal.integer_digits, whole,
                             context.refinements, context.stats.divisions,
                             context.stats.division_chunks,
                             context.root.digit_steps, context.root.trial_steps,
                             context.root.limb_ops, context.root.anchor_trials);
    } catch (...) {
        translate_error(std::current_exception());
        return nullptr;
    }
}
} // namespace xor_affine_binding
#endif
