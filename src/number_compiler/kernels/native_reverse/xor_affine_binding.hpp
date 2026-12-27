#ifndef NUMBER_COMPILER_NATIVE_REVERSE_XOR_AFFINE_BINDING_HPP
#define NUMBER_COMPILER_NATIVE_REVERSE_XOR_AFFINE_BINDING_HPP

#include "../native_common/certified_affine_root.hpp"
#include "../native_common/certified_root.hpp"
#include "xor_rational_query.hpp"
#include <Python.h>
#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <initializer_list>

namespace xor_affine_binding {
template <auto build_bands, auto translate_error>
PyObject *call(PyObject * /*unused*/, PyObject *args) {
    std::array<PyObject *, 7> fields{};
    if (PyArg_ParseTuple(args, "OOOOOOO:xor_affine_query_action", fields.data(),
                         &fields[1], &fields[2], &fields[3], &fields[4],
                         &fields[5], &fields[6]) == 0) {
        return nullptr;
    }
    std::array<unsigned long, 7> values{};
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
    const auto offset = values[0], radicand = values[1], divisor = values[2];
    if (offset > 15U || radicand == 0U || radicand > 255U || divisor == 0U ||
        divisor > 15U || values[3] == 0U || values[3] > 20U ||
        values[4] == 0U || values[4] > 24U || values[5] < 8U ||
        values[5] > 512U || (values[6] != 2U && values[6] != 3U)) {
        Py_RETURN_NONE;
    }
    using namespace number_compiler::native;
    certified_root::Context root{static_cast<unsigned>(radicand), 1U, 0U};
    unsigned anchor = 0;
    if (!certified_root::small_sqrt(root, root.numerator, anchor) ||
        static_cast<unsigned long>(anchor) * anchor == radicand) {
        Py_RETURN_NONE;
    }
    root.whole = anchor;
    const auto bits = static_cast<unsigned>(
        std::bit_width(std::max({offset, radicand, divisor, 1UL})));
    const auto whole = static_cast<unsigned>((offset + anchor) / divisor);
    certified_affine_root::Context context{
        root,
        static_cast<unsigned>(offset),
        static_cast<unsigned>(divisor),
        bits,
        whole,
    };
    std::array<std::uint8_t, xor_rational_query::max_digits> digits{};
    if (!certified_affine_root::refine(&context, 0U, digits)) {
        Py_RETURN_NONE;
    }
    xor_rational_query::Source source(
        static_cast<unsigned>(values[6]), whole, certified_affine_root::refine,
        &context, context.source_cost, certified_affine_root::cost);
    xor_rational_query::Proposal proposal;
    try {
        if (!xor_rational_query::issue_source(
                source, static_cast<unsigned>(values[3]),
                static_cast<unsigned>(values[4]),
                static_cast<unsigned>(values[5]),
                static_cast<unsigned>(values[6]), proposal)) {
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
