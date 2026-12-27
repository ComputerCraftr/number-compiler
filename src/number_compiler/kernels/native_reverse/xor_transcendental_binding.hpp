#ifndef NUMBER_COMPILER_NATIVE_REVERSE_XOR_TRANSCENDENTAL_BINDING_HPP
#define NUMBER_COMPILER_NATIVE_REVERSE_XOR_TRANSCENDENTAL_BINDING_HPP

#include "../native_common/certified_e.hpp"
#include "../native_common/certified_pi.hpp"
#include "xor_rational_query.hpp"
#include <Python.h>
#include <array>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <type_traits>

namespace xor_transcendental_binding {
// The query doubles source precision and may only request these bounded
// stages. Shared refinement remains the source and cost authority.
template <bool is_e>
using SourceContext =
    std::conditional_t<is_e, number_compiler::native::certified_e::Context,
                       number_compiler::native::certified_pi::SourceContext>;

template <bool is_e>
inline bool refine_source(
    void *opaque, unsigned target,
    std::array<std::uint8_t, xor_rational_query::max_digits> &digits) {
    if constexpr (is_e) {
        return number_compiler::native::certified_e::refine(opaque, target,
                                                            digits);
    } else {
        if (target != 0U && target != 8U && target != 16U && target != 32U) {
            return false;
        }
        return number_compiler::native::certified_pi::refine(
            *static_cast<SourceContext<false> *>(opaque), target, digits);
    }
}
template <bool is_e> inline unsigned source_cost(void *opaque) {
    return static_cast<SourceContext<is_e> *>(opaque)->source_cost;
}

template <bool is_e, auto build_bands, auto translate_error>
PyObject *call(PyObject * /*unused*/, PyObject *args) {
    std::array<PyObject *, 5> fields{};
    if (PyArg_ParseTuple(args,
                         is_e ? "OOOOO:xor_e_query_action"
                              : "OOOOO:xor_pi_query_action",
                         fields.data(), &fields[1], &fields[2], &fields[3],
                         &fields[4]) == 0) {
        return nullptr;
    }
    std::array<unsigned long, 5> values{};
    for (std::size_t position = 0; position < fields.size(); ++position) {
        if (PyLong_CheckExact(fields[position]) == 0) {
            PyErr_SetString(PyExc_TypeError,
                            is_e ? "e query requires exact integers"
                                 : "pi query requires exact integers");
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
    SourceContext<is_e> context{
        static_cast<unsigned>(values[0]),
    };
    std::array<std::uint8_t, xor_rational_query::max_digits> digits{};
    if (!refine_source<is_e>(&context, 0U, digits)) {
        Py_RETURN_NONE;
    }
    xor_rational_query::Source source(
        static_cast<unsigned>(values[4]), context.offset + (is_e ? 2U : 3U),
        refine_source<is_e>, &context, context.source_cost, source_cost<is_e>);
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
        if constexpr (is_e) {
            return Py_BuildValue(
                "(NIIIIIIIIII)", bands, proposal.synchronized,
                proposal.source_digits, proposal.selected_actions,
                proposal.integer_digits, context.offset + 2U,
                context.refinements, context.stats.divisions,
                context.stats.division_chunks, context.factorial_steps,
                context.small_multiplications);
        } else {
            return Py_BuildValue("(NIIIIIIII)", bands, proposal.synchronized,
                                 proposal.source_digits,
                                 proposal.selected_actions,
                                 proposal.integer_digits, context.offset + 3U,
                                 context.refinements, context.stats.divisions,
                                 context.stats.division_chunks);
        }
    } catch (...) {
        translate_error(std::current_exception());
        return nullptr;
    }
}

} // namespace xor_transcendental_binding
#endif
