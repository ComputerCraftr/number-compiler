#ifndef NUMBER_COMPILER_NATIVE_REVERSE_XOR_PI_BINDING_HPP
#define NUMBER_COMPILER_NATIVE_REVERSE_XOR_PI_BINDING_HPP

#include "../native_common/certified_pi.hpp"
#include "xor_rational_query.hpp"
#include <Python.h>
#include <array>
#include <cstddef>
#include <cstdint>
#include <exception>

namespace xor_pi_binding {
// The query doubles source precision and may only request these bounded
// stages. Shared refinement remains the source and cost authority.
inline bool refine_source(
    void *opaque, unsigned target,
    std::array<std::uint8_t, xor_rational_query::max_digits> &digits) {
    if (target != 0U && target != 8U && target != 16U && target != 32U) {
        return false;
    }
    auto &context =
        *static_cast<number_compiler::native::certified_pi::SourceContext *>(
            opaque);
    return number_compiler::native::certified_pi::refine(context, target,
                                                         digits);
}
inline unsigned source_cost(void *opaque) {
    return static_cast<number_compiler::native::certified_pi::SourceContext *>(
               opaque)
        ->source_cost;
}

template <auto build_bands, auto translate_error>
PyObject *call(PyObject * /*unused*/, PyObject *args) {
    std::array<PyObject *, 5> fields{};
    if (PyArg_ParseTuple(args, "OOOOO:xor_pi_query_action", fields.data(),
                         &fields[1], &fields[2], &fields[3], &fields[4]) == 0) {
        return nullptr;
    }
    std::array<unsigned long, 5> values{};
    for (std::size_t position = 0; position < fields.size(); ++position) {
        if (PyLong_CheckExact(fields[position]) == 0) {
            PyErr_SetString(PyExc_TypeError,
                            "pi query requires exact integers");
            return nullptr;
        }
        values[position] = PyLong_AsUnsignedLong(fields[position]);
        if (PyErr_Occurred() != nullptr) {
            return nullptr;
        }
    }
    if (values[0] > 4095U || values[1] == 0U || values[1] > 20U ||
        values[2] == 0U || values[2] > 24U || values[3] < 8U ||
        values[3] > 512U || (values[4] != 2U && values[4] != 3U)) {
        Py_RETURN_NONE;
    }
    number_compiler::native::certified_pi::SourceContext context{
        static_cast<unsigned>(values[0]),
    };
    std::array<std::uint8_t, xor_rational_query::max_digits> digits{};
    if (!refine_source(&context, 0U, digits)) {
        Py_RETURN_NONE;
    }
    xor_rational_query::Source source(
        static_cast<unsigned>(values[4]), context.offset + 3U, refine_source,
        &context, context.source_cost, source_cost);
    xor_rational_query::Proposal proposal;
    try {
        if (!xor_rational_query::issue_source(
                source, static_cast<unsigned>(values[1]),
                static_cast<unsigned>(values[2]),
                static_cast<unsigned>(values[3]),
                static_cast<unsigned>(values[4]), proposal)) {
            Py_RETURN_NONE;
        }
        PyObject *bands = build_bands(proposal);
        if (bands == nullptr) {
            return nullptr;
        }
        return Py_BuildValue("(NIIIIIIII)", bands, proposal.synchronized,
                             proposal.source_digits, proposal.selected_actions,
                             proposal.integer_digits, context.offset + 3U,
                             context.refinements, context.stats.divisions,
                             context.stats.division_chunks);
    } catch (...) {
        translate_error(std::current_exception());
        return nullptr;
    }
}

} // namespace xor_pi_binding
#endif
