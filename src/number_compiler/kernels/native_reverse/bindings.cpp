#include "../native_common/module_init.h"
#include "backward_radix_binding.hpp"
#include "xor_affine_binding.hpp"
#include <Python.h>

#include "causal_add.hpp"
#include "octal_word_action.hpp"
#include "reflected_multiply_engine.hpp"
#include "small_radix.hpp"
#include "xor_rational_query.hpp"
#include "xor_root_binding.hpp"
#include "xor_transcendental_binding.hpp"

#include <array>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <new>
#include <string>
#include <utility>
#include <vector>

namespace {
constexpr int max_diagonal_side = 7;
constexpr int max_iterations = 1'000'000;
constexpr int max_source_size = 32'000'000;
constexpr int max_cartier_size = 262'144;
constexpr int max_laurent_steps = 16'384;
constexpr int max_laurent_extent = 20'000;
constexpr int max_add_steps = 65'536;
constexpr auto max_add_cells = 4'194'304ULL;
constexpr int last_decimal_digit = 9;
constexpr int max_guard_returns = 512;
constexpr int max_guard_cells = 8'192;
constexpr int max_small_radix_size = 4'000'000;
constexpr unsigned max_octal_width = 20;

std::vector<std::uint8_t> symbols(const char *data, Py_ssize_t size) {
    return {data, data + size};
}

void translate_exception(std::exception_ptr error) {
    try {
        std::rethrow_exception(std::move(error));
    } catch (const std::bad_alloc &) {
        PyErr_NoMemory();
    } catch (const std::exception &failure) {
        PyErr_SetString(PyExc_ValueError, failure.what());
    } catch (...) {
        PyErr_SetString(PyExc_RuntimeError, "unknown native reversal failure");
    }
}

PyObject *multiply_impl(PyObject *args, int report_front) {
    const char *source = nullptr;
    Py_ssize_t size = 0;
    int multiplier = 0;
    long long steps = 0;
    int side = 0;
    if (PyArg_ParseTuple(args, "s#iLi", &source, &size, &multiplier, &steps,
                         &side) == 0) {
        return nullptr;
    }
    if ((side < 3 || side > max_diagonal_side) || steps < 0 ||
        steps > max_iterations || size < 0 || size > max_source_size) {
        PyErr_SetString(PyExc_ValueError,
                        "native diagonal exceeds its finite limits");
        return nullptr;
    }
    try {
        const auto result = reflected_multiply::nth(
            std::string(source, static_cast<std::size_t>(size)), multiplier,
            steps, "diagonal", side);
        if (PyErr_CheckSignals() < 0) {
            return nullptr;
        }
        const auto &work = result.stats;
        const auto table_storage =
            static_cast<unsigned long long>(work.table_bytes) +
            static_cast<unsigned long long>(work.table_aux_bytes);
        if (report_front == 2) {
            PyObject *receipt = Py_BuildValue(
                "s#(KKKKKKdd)(KKKKKKKKKKKKKKKKKKKKK)", result.digits.data(),
                static_cast<Py_ssize_t>(result.digits.size()),
                static_cast<unsigned long long>(work.tiles),
                static_cast<unsigned long long>(work.fringe_gates),
                static_cast<unsigned long long>(work.rows),
                static_cast<unsigned long long>(work.word_updates),
                static_cast<unsigned long long>(work.table_entries),
                table_storage, work.setup_ms, work.eval_ms,
                static_cast<unsigned long long>(work.macro_hits),
                static_cast<unsigned long long>(work.macro_joins),
                static_cast<unsigned long long>(work.macro_leaves),
                static_cast<unsigned long long>(work.macro_skipped),
                static_cast<unsigned long long>(work.macro_nodes),
                static_cast<unsigned long long>(work.macro_actions),
                static_cast<unsigned long long>(work.macro_bands),
                static_cast<unsigned long long>(work.macro_refusals),
                static_cast<unsigned long long>(work.macro_bytes),
                static_cast<unsigned long long>(work.macro_reclaims),
                static_cast<unsigned long long>(work.macro_hit_words),
                static_cast<unsigned long long>(work.cartier_states),
                static_cast<unsigned long long>(work.cartier_cells),
                static_cast<unsigned long long>(work.cartier_regions),
                static_cast<unsigned long long>(work.cartier_digits),
                static_cast<unsigned long long>(work.cartier_port_builds),
                static_cast<unsigned long long>(work.cartier_band_words),
                static_cast<unsigned long long>(work.macro_committed_blocks),
                static_cast<unsigned long long>(work.macro_resumed_blocks),
                static_cast<unsigned long long>(
                    work.macro_numeric_materializations),
                static_cast<unsigned long long>(work.macro_text_publications));
            if (receipt == nullptr || side <= 4) {
                return receipt;
            }
            const auto &spatial = work.spatial;
            PyObject *extra = Py_BuildValue(
                work.zero_strip_actions != 0 ? "(KKKKKKKKKK)" : "(KKKKKKKKK)",
                static_cast<unsigned long long>(spatial.roots),
                static_cast<unsigned long long>(spatial.root_hits),
                static_cast<unsigned long long>(spatial.hits),
                static_cast<unsigned long long>(spatial.joins),
                static_cast<unsigned long long>(spatial.leaves),
                static_cast<unsigned long long>(spatial.owners),
                static_cast<unsigned long long>(spatial.aliases),
                static_cast<unsigned long long>(spatial.refusals),
                static_cast<unsigned long long>(spatial.bytes),
                static_cast<unsigned long long>(work.zero_strip_actions));
            if (extra == nullptr) {
                Py_DECREF(receipt);
                return nullptr;
            }
            PyObject *combined =
                PySequence_Concat(PyTuple_GetItem(receipt, 2), extra);
            Py_DECREF(extra);
            if (combined == nullptr) {
                Py_DECREF(receipt);
                return nullptr;
            }
            if (PyTuple_SetItem(receipt, 2, combined) < 0) {
                Py_DECREF(receipt);
                return nullptr;
            }
            return receipt;
        }
        return Py_BuildValue(
            (report_front != 0) ? "s#(KKKKKKdd)KKKKK" : "s#(KKKKKKdd)",
            result.digits.data(), static_cast<Py_ssize_t>(result.digits.size()),
            static_cast<unsigned long long>(work.tiles),
            static_cast<unsigned long long>(work.fringe_gates),
            static_cast<unsigned long long>(work.rows),
            static_cast<unsigned long long>(work.word_updates),
            static_cast<unsigned long long>(work.table_entries), table_storage,
            work.setup_ms, work.eval_ms,
            static_cast<unsigned long long>(work.front_columns),
            static_cast<unsigned long long>(work.front_probes),
            static_cast<unsigned long long>(work.train_columns),
            static_cast<unsigned long long>(work.train_words_skipped),
            static_cast<unsigned long long>(work.train_ready_lookups));
    } catch (...) {
        translate_exception(std::current_exception());
        return nullptr;
    }
}

PyObject *multiply(PyObject * /*unused*/, PyObject *args) {
    return multiply_impl(args, 0);
}
PyObject *multiply_front_profiled(PyObject * /*unused*/, PyObject *args) {
    return multiply_impl(args, 1);
}
PyObject *multiply_macro_profiled(PyObject * /*unused*/, PyObject *args) {
    return multiply_impl(args, 2);
}

PyObject *guarded_cartier_band(PyObject * /*unused*/, PyObject *args) {
    const char *source = nullptr;
    const char *mask = nullptr;
    Py_ssize_t size = 0;
    Py_ssize_t mask_size = 0;
    int multiplier = 0;
    Py_ssize_t pairs = 0;
    Py_ssize_t point = 0;
    if (PyArg_ParseTuple(args, "s#inny#", &source, &size, &multiplier, &pairs,
                         &point, &mask, &mask_size) == 0) {
        return nullptr;
    }
    if (size < 1 || size > max_cartier_size || pairs < 0 || point < 0 ||
        point > size) {
        PyErr_SetString(PyExc_ValueError,
                        "guarded Cartier source exceeds geometry");
        return nullptr;
    }
    try {
        const auto answer = reflected_multiply::guarded_cartier_band(
            std::string(source, static_cast<std::size_t>(size)), multiplier,
            static_cast<unsigned long long>(pairs),
            static_cast<std::size_t>(point),
            std::string_view(mask, static_cast<std::size_t>(mask_size)));
        if (PyErr_CheckSignals() < 0) {
            return nullptr;
        }
        if (!answer) {
            Py_RETURN_NONE;
        }
        const auto &mark = *answer;
        return Py_BuildValue(
            "(iiiiKKKKKKK)", mark.digit, mark.left, mark.right, mark.emitted,
            static_cast<unsigned long long>(mark.possible),
            static_cast<unsigned long long>(mark.unavoidable),
            static_cast<unsigned long long>(mark.classes),
            static_cast<unsigned long long>(mark.order),
            static_cast<unsigned long long>(mark.stats.cartier_states),
            static_cast<unsigned long long>(mark.stats.cartier_cells),
            static_cast<unsigned long long>(mark.stats.macro_bytes));
    } catch (...) {
        translate_exception(std::current_exception());
        return nullptr;
    }
}

PyObject *add_laurent(PyObject * /*unused*/, PyObject *args) {
    const char *source = nullptr;
    Py_ssize_t size = 0;
    unsigned long long steps = 0;
    if (PyArg_ParseTuple(args, "s#K", &source, &size, &steps) == 0) {
        return nullptr;
    }
    if (steps > max_laurent_steps || size < 1 || size > max_laurent_extent ||
        static_cast<unsigned long long>(size) > max_laurent_extent - steps) {
        PyErr_SetString(PyExc_ValueError,
                        "native Laurent exceeds finite limits");
        return nullptr;
    }
    try {
        const auto out = causal_add::project_laurent(
            std::string(source, static_cast<std::size_t>(size)), steps);
        if (PyErr_CheckSignals() < 0) {
            return nullptr;
        }
        return Py_BuildValue(
            "(iiiiii)KK", out.source, out.source_reverse, out.forward,
            out.reverse, out.first, out.second,
            static_cast<unsigned long long>(out.work.bands),
            static_cast<unsigned long long>(out.work.weighted_tiles));
    } catch (...) {
        translate_exception(std::current_exception());
        return nullptr;
    }
}

PyObject *add(PyObject * /*unused*/, PyObject *args) {
    const char *source = nullptr;
    Py_ssize_t size = 0;
    unsigned long long steps = 0;
    unsigned long long cap = 0;
    int height = 0;
    int width = 0;
    if (PyArg_ParseTuple(args, "y#KiiK", &source, &size, &steps, &height,
                         &width, &cap) == 0) {
        return nullptr;
    }
    if (steps > max_add_steps || cap == 0 || cap > max_add_cells) {
        PyErr_SetString(PyExc_ValueError,
                        "native causal band exceeds its finite limits");
        return nullptr;
    }
    try {
        const auto result = causal_add::advance(
            symbols(source, size), {steps, height, width, cap, false});
        if (PyErr_CheckSignals() < 0) {
            return nullptr;
        }
        const auto &work = result.work;
        return Py_BuildValue(
            "y#(KKKKKK)", reinterpret_cast<const char *>(result.pairs.data()),
            static_cast<Py_ssize_t>(result.pairs.size()),
            static_cast<unsigned long long>(work.states),
            static_cast<unsigned long long>(work.bands),
            static_cast<unsigned long long>(work.joins),
            static_cast<unsigned long long>(work.pulls),
            static_cast<unsigned long long>(work.births),
            static_cast<unsigned long long>(work.peak_table_bytes));
    } catch (...) {
        translate_exception(std::current_exception());
        return nullptr;
    }
}

PyObject *add_folded_impl(PyObject *args, bool joint_enabled,
                          bool track_width = false) {
    const char *source = nullptr;
    Py_ssize_t size = 0;
    PyObject *center_obj = nullptr;
    PyObject *steps_obj = nullptr;
    PyObject *cap_obj = nullptr;
    if (PyArg_ParseTuple(args, "y#OOO", &source, &size, &center_obj, &steps_obj,
                         &cap_obj) == 0) {
        return nullptr;
    }
    if (!PyLong_CheckExact(center_obj) || !PyLong_CheckExact(steps_obj) ||
        !PyLong_CheckExact(cap_obj)) {
        PyErr_SetString(PyExc_TypeError,
                        "folded center, steps and cap require exact integers");
        return nullptr;
    }
    const long center = PyLong_AsLong(center_obj);
    if (center == -1 && (PyErr_Occurred() != nullptr)) {
        return nullptr;
    }
    const auto steps = PyLong_AsUnsignedLongLong(steps_obj);
    if (steps == static_cast<unsigned long long>(-1) &&
        (PyErr_Occurred() != nullptr)) {
        return nullptr;
    }
    const auto cap = PyLong_AsUnsignedLongLong(cap_obj);
    if (cap == static_cast<unsigned long long>(-1) &&
        (PyErr_Occurred() != nullptr)) {
        return nullptr;
    }
    if (size < 0 || size > max_source_size || center < -1 ||
        center > last_decimal_digit || steps > max_add_steps || cap == 0 ||
        cap > max_add_cells) {
        PyErr_SetString(PyExc_ValueError,
                        "native folded band exceeds its finite limits");
        return nullptr;
    }
    try {
        const auto result = causal_add::advance_folded(
            symbols(source, size),
            {int(center), steps, cap, joint_enabled, track_width});
        if (PyErr_CheckSignals() < 0) {
            return nullptr;
        }
        const auto &work = result.work;
        if (track_width) {
            return Py_BuildValue(
                "y#iK",
                result.pairs.empty()
                    ? ""
                    : reinterpret_cast<const char *>(result.pairs.data()),
                static_cast<Py_ssize_t>(result.pairs.size()), result.center,
                static_cast<unsigned long long>(work.input_width_sum));
        }
        return Py_BuildValue(
            "y#i(KKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKK)",
            result.pairs.empty()
                ? ""
                : reinterpret_cast<const char *>(result.pairs.data()),
            static_cast<Py_ssize_t>(result.pairs.size()), result.center,
            static_cast<unsigned long long>(work.states),
            static_cast<unsigned long long>(work.bands),
            static_cast<unsigned long long>(work.joins),
            static_cast<unsigned long long>(work.pulls),
            static_cast<unsigned long long>(work.births),
            static_cast<unsigned long long>(work.peak_table_bytes),
            static_cast<unsigned long long>(work.hinge_cells),
            static_cast<unsigned long long>(work.joint_bands),
            static_cast<unsigned long long>(work.joint_columns),
            static_cast<unsigned long long>(work.joint_probes),
            static_cast<unsigned long long>(work.joint_collar_cells),
            static_cast<unsigned long long>(work.joint_clock_13),
            static_cast<unsigned long long>(work.joint_clock_7),
            static_cast<unsigned long long>(work.joint_clock_two_births),
            static_cast<unsigned long long>(work.joint_clock_one_birth),
            static_cast<unsigned long long>(work.join_bank_probes),
            static_cast<unsigned long long>(work.join_bank_builds),
            static_cast<unsigned long long>(work.join_bank_row_compares),
            static_cast<unsigned long long>(work.join_bank_slots),
            static_cast<unsigned long long>(work.tile_attempts),
            static_cast<unsigned long long>(work.tile_actions),
            static_cast<unsigned long long>(work.tile_cores),
            static_cast<unsigned long long>(work.tile_refusals),
            static_cast<unsigned long long>(work.tile_converted_pairs),
            static_cast<unsigned long long>(work.tile_peak_bytes),
            static_cast<unsigned long long>(work.tile_edge_clocks),
            static_cast<unsigned long long>(work.frontier_probes),
            static_cast<unsigned long long>(work.frontier_steps),
            static_cast<unsigned long long>(work.frontier_hits),
            static_cast<unsigned long long>(work.frontier_joins),
            static_cast<unsigned long long>(work.frontier_leaves),
            static_cast<unsigned long long>(work.frontier_skipped_columns),
            static_cast<unsigned long long>(work.frontier_nodes),
            static_cast<unsigned long long>(work.frontier_admission_columns),
            static_cast<unsigned long long>(work.frontier_peak_bytes),
            static_cast<unsigned long long>(work.frontier_reclaims),
            static_cast<unsigned long long>(work.tile_macro_spans),
            static_cast<unsigned long long>(work.tile_macro_cores),
            static_cast<unsigned long long>(work.tile_macro_source_words),
            static_cast<unsigned long long>(work.frontier_marker_runs),
            static_cast<unsigned long long>(work.tile_marker_spans),
            static_cast<unsigned long long>(work.tile_marker_cores),
            static_cast<unsigned long long>(work.tile_eight_actions),
            static_cast<unsigned long long>(work.tile_sixteen_actions),
            static_cast<unsigned long long>(work.tile_sixteen_hits),
            static_cast<unsigned long long>(work.tile_deep_refusals));
    } catch (...) {
        translate_exception(std::current_exception());
        return nullptr;
    }
}

PyObject *add_folded(PyObject * /*unused*/, PyObject *args) {
    return add_folded_impl(args, false);
}

PyObject *add_folded_joint4(PyObject * /*unused*/, PyObject *args) {
    return add_folded_impl(args, true);
}

PyObject *add_folded_width(PyObject * /*unused*/, PyObject *args) {
    return add_folded_impl(args, false, true);
}

PyObject *add_folded_joint4_width(PyObject * /*unused*/, PyObject *args) {
    return add_folded_impl(args, true, true);
}

PyObject *guard98(PyObject * /*unused*/, PyObject *args) {
    const char *source = nullptr;
    Py_ssize_t size = 0;
    int returns = 0;
    int endpoint = 0;
    unsigned long long cap = 0;
    if (PyArg_ParseTuple(args, "y#ipK", &source, &size, &returns, &endpoint,
                         &cap) == 0) {
        return nullptr;
    }
    if (returns < 1 || returns > max_guard_returns || cap < 1 ||
        cap > max_guard_cells) {
        PyErr_SetString(PyExc_ValueError,
                        "native border guard exceeds its finite limits");
        return nullptr;
    }
    try {
        const auto result = causal_add::guard98(symbols(source, size), returns,
                                                endpoint != 0, cap);
        if (PyErr_CheckSignals() < 0) {
            return nullptr;
        }
        return Py_BuildValue("IKK", result.mask,
                             static_cast<unsigned long long>(result.nodes),
                             static_cast<unsigned long long>(result.appends));
    } catch (...) {
        translate_exception(std::current_exception());
        return nullptr;
    }
}

PyObject *guard_profile_result(const causal_add::GuardResult &result) {
    const auto &work = result.work;
    return Py_BuildValue(
        "(IKK{s:K,s:K,s:K,s:K,s:K,s:K,s:K,s:K})", result.mask,
        static_cast<unsigned long long>(result.nodes),
        static_cast<unsigned long long>(result.appends), "source_reads",
        static_cast<unsigned long long>(work.source_reads), "summary_joins",
        static_cast<unsigned long long>(work.summary_joins), "phase_windows",
        static_cast<unsigned long long>(work.phase_windows), "fused_births",
        static_cast<unsigned long long>(work.fused_births), "fused_diagonals",
        static_cast<unsigned long long>(work.fused_diagonals),
        "contracted_columns",
        static_cast<unsigned long long>(work.contracted_columns),
        "grammar_nodes", static_cast<unsigned long long>(work.grammar_nodes),
        "grammar_appends",
        static_cast<unsigned long long>(work.grammar_appends));
}

PyObject *guard98_profile(PyObject * /*unused*/, PyObject *args) {
    const char *source = nullptr;
    Py_ssize_t size = 0;
    int returns = 0;
    int endpoint = 0;
    int fused = 1;
    unsigned long long cap = 0;
    if (PyArg_ParseTuple(args, "y#ipK|p", &source, &size, &returns, &endpoint,
                         &cap, &fused) == 0) {
        return nullptr;
    }
    if (size < 1 || size > max_source_size || returns < 1 ||
        returns > max_guard_returns || cap < 1 || cap > max_guard_cells) {
        PyErr_SetString(PyExc_ValueError,
                        "native border guard exceeds its finite limits");
        return nullptr;
    }
    try {
        const auto result = causal_add::guard98_profile(
            symbols(source, size), returns, endpoint != 0, cap, fused != 0);
        if (PyErr_CheckSignals() < 0) {
            return nullptr;
        }
        return guard_profile_result(result);
    } catch (...) {
        translate_exception(std::current_exception());
        return nullptr;
    }
}

PyObject *guard98_grammar(PyObject * /*unused*/, PyObject *args) {
    const char *prefix = nullptr;
    const char *suffix = nullptr;
    Py_ssize_t prefix_size = 0;
    Py_ssize_t suffix_size = 0;
    int returns = 0;
    int endpoint = 0;
    unsigned long long cap = 0;
    PyObject *input = nullptr;
    if (PyArg_ParseTuple(args, "y#Oy#ipK", &prefix, &prefix_size, &input,
                         &suffix, &suffix_size, &returns, &endpoint,
                         &cap) == 0) {
        return nullptr;
    }
    if (prefix_size < 1 || prefix_size > max_source_size || suffix_size < 0 ||
        suffix_size > max_source_size || returns < 1 ||
        returns > max_guard_returns || cap < 1 || cap > max_guard_cells ||
        (!PyTuple_CheckExact(input) && !PyList_CheckExact(input))) {
        PyErr_SetString(PyExc_ValueError,
                        "invalid bounded phase grammar request");
        return nullptr;
    }
    const Py_ssize_t size = PySequence_Size(input);
    if (size < 0) {
        return nullptr;
    }
    if (static_cast<unsigned long long>(size) >= cap) {
        PyErr_SetString(PyExc_ValueError,
                        "conditional guard quotient budget exceeded");
        return nullptr;
    }
    PyObject *sequence =
        PySequence_Fast(input, "phase grammar must be a sequence");
    if (sequence == nullptr) {
        return nullptr;
    }
    try {
        std::vector<causal_add::GrammarNode> program;
        program.reserve(static_cast<std::size_t>(size));
        for (Py_ssize_t index = 0; index < size; ++index) {
            int kind = 0;
            unsigned long long first = 0;
            unsigned long long second = 0;
            if (PyArg_ParseTuple(PySequence_Fast_GET_ITEM(sequence, index),
                                 "iKK", &kind, &first, &second) == 0) {
                Py_DECREF(sequence);
                return nullptr;
            }
            program.push_back({kind, first, second});
        }
        Py_DECREF(sequence);
        sequence = nullptr;
        const auto result = causal_add::guard98_grammar(
            symbols(prefix, prefix_size), program, symbols(suffix, suffix_size),
            returns, endpoint != 0, cap);
        if (PyErr_CheckSignals() < 0) {
            return nullptr;
        }
        return guard_profile_result(result);
    } catch (...) {
        Py_XDECREF(sequence);
        translate_exception(std::current_exception());
        return nullptr;
    }
}

PyObject *add_small_radix(PyObject * /*unused*/, PyObject *args) {
    const char *source = nullptr;
    Py_ssize_t size = 0;
    PyObject *radix = nullptr;
    PyObject *duration = nullptr;
    if (PyArg_ParseTuple(args, "y#OO", &source, &size, &radix, &duration) ==
        0) {
        return nullptr;
    }
    if (!PyLong_CheckExact(radix) || !PyLong_CheckExact(duration)) {
        PyErr_SetString(PyExc_TypeError,
                        "radix and step count must be integers");
        return nullptr;
    }
    const auto base = PyLong_AsLong(radix);
    const auto steps = PyLong_AsUnsignedLongLong(duration);
    if (PyErr_Occurred() != nullptr) {
        return nullptr;
    }
    if ((base != 2 && base != 3) || size < 1 || size > max_small_radix_size ||
        steps > max_iterations) {
        PyErr_SetString(PyExc_ValueError, "invalid small radix request");
        return nullptr;
    }
    try {
        const auto word = symbols(source, size);
        const auto result = base == 2 ? small_radix::advance<2>(word, steps)
                                      : small_radix::advance<3>(word, steps);
        if (PyErr_CheckSignals() < 0) {
            return nullptr;
        }
        return Py_BuildValue(
            "y#(KKKK)", reinterpret_cast<const char *>(result.digits.data()),
            static_cast<Py_ssize_t>(result.digits.size()),
            static_cast<unsigned long long>(result.rows),
            static_cast<unsigned long long>(result.words),
            static_cast<unsigned long long>(result.full_words),
            static_cast<unsigned long long>(result.births));
    } catch (...) {
        translate_exception(std::current_exception());
        return nullptr;
    }
}

PyObject *octal_word_action(PyObject * /*unused*/, PyObject *args) {
    unsigned long long source = 0;
    unsigned long long reflected = 0;
    unsigned width = 0;
    unsigned mode = 0;
    if (PyArg_ParseTuple(args, "KKII", &source, &reflected, &width, &mode) ==
        0) {
        return nullptr;
    }
    try {
        const auto action = octal_word::compile(source, reflected, width, mode);
        PyObject *rows = PyTuple_New(action.count);
        if (rows == nullptr) {
            return nullptr;
        }
        for (unsigned index = 0; index < action.count; ++index) {
            const auto &row = action.rows[index];
            PyObject *value = Py_BuildValue(
                "KII", static_cast<unsigned long long>(row.digits), row.outlet,
                row.extent);
            if (value == nullptr) {
                Py_DECREF(rows);
                return nullptr;
            }
            PyTuple_SET_ITEM(rows, index, value);
        }
        return rows;
    } catch (...) {
        translate_exception(std::current_exception());
        return nullptr;
    }
}

PyObject *octal_word_selected_action(PyObject * /*unused*/, PyObject *args) {
    constexpr std::size_t arity = 5;
    std::array<PyObject *, arity> fields{};
    if (PyArg_ParseTuple(args, "OOOOO:octal_word_selected_action",
                         fields.data(), &fields[1], &fields[2], &fields[3],
                         &fields[4]) == 0) {
        return nullptr;
    }
    std::array<unsigned long long, arity> values{};
    for (std::size_t index = 0; index < values.size(); ++index) {
        if (PyLong_CheckExact(fields[index]) == 0) {
            PyErr_SetString(PyExc_TypeError,
                            "octal action requires exact integers");
            return nullptr;
        }
        values[index] = PyLong_AsUnsignedLongLong(fields[index]);
        if (PyErr_Occurred() != nullptr) {
            return nullptr;
        }
    }
    if (values[2] < 1 || values[2] > max_octal_width ||
        (values[3] != 2 && values[3] != 3) || values[4] >= values[3]) {
        PyErr_SetString(PyExc_ValueError, "invalid selected octal action");
        return nullptr;
    }
    try {
        const auto row = octal_word::selected(
            values[0], values[1], static_cast<unsigned>(values[2]),
            static_cast<unsigned>(values[3]), static_cast<unsigned>(values[4]));
        return Py_BuildValue("(KII)",
                             static_cast<unsigned long long>(row.digits),
                             row.outlet, row.extent);
    } catch (...) {
        translate_exception(std::current_exception());
        return nullptr;
    }
}

PyObject *xor_query_band(const xor_rational_query::Band &band) {
    constexpr Py_ssize_t band_fields = 8;
    PyObject *result = PyTuple_New(band_fields);
    if (result == nullptr) {
        return nullptr;
    }
    const std::array<const std::uint8_t *, 5> arrays = {
        band.fraction.data(), band.product.data(), band.lower.data(),
        band.left.data(),     band.right.data(),
    };
    const std::array<unsigned, 5> sizes = {
        band.fraction_size, band.product_size, band.lower_size,
        band.count,         band.count,
    };
    for (std::size_t index = 0; index < arrays.size(); ++index) {
        auto *value = PyBytes_FromStringAndSize(
            reinterpret_cast<const char *>(arrays[index]), sizes[index]);
        if (value == nullptr) {
            Py_DECREF(result);
            return nullptr;
        }
        PyTuple_SET_ITEM(result, static_cast<Py_ssize_t>(index), value);
    }
    auto *output = PyBytes_FromStringAndSize(
        reinterpret_cast<const char *>(band.output.data()), band.count);
    auto *incoming = PyLong_FromUnsignedLong(band.incoming);
    auto *work = PyLong_FromUnsignedLong(band.issuer_work);
    if (output == nullptr || incoming == nullptr || work == nullptr) {
        Py_XDECREF(output);
        Py_XDECREF(incoming);
        Py_XDECREF(work);
        Py_DECREF(result);
        return nullptr;
    }
    PyTuple_SET_ITEM(result, 5, output);
    PyTuple_SET_ITEM(result, 6, incoming);
    PyTuple_SET_ITEM(result, 7, work);
    return result;
}

PyObject *xor_query_bands(const xor_rational_query::Proposal &proposal) {
    PyObject *bands = PyTuple_New(3);
    if (bands == nullptr) {
        return nullptr;
    }
    for (std::size_t index = 0; index < proposal.bands.size(); ++index) {
        auto *band = xor_query_band(proposal.bands[index]);
        if (band == nullptr) {
            Py_DECREF(bands);
            return nullptr;
        }
        PyTuple_SET_ITEM(bands, static_cast<Py_ssize_t>(index), band);
    }
    return bands;
}

PyObject *xor_rational_query_action(PyObject * /*unused*/, PyObject *args) {
    constexpr std::size_t arity = 6;
    constexpr auto multiplier_index = arity - 1;
    constexpr unsigned max_query_tail = 512;
    std::array<PyObject *, arity> fields{};
    if (PyArg_ParseTuple(args, "OOOOO|O:xor_rational_query_action",
                         fields.data(), &fields[1], &fields[2], &fields[3],
                         &fields[4], &fields[multiplier_index]) == 0) {
        return nullptr;
    }
    std::array<unsigned long, arity> values{};
    values[multiplier_index] = 2;
    for (std::size_t index = 0; index < values.size(); ++index) {
        if (fields[index] == nullptr) {
            continue;
        }
        if (PyLong_CheckExact(fields[index]) == 0) {
            PyErr_SetString(PyExc_TypeError,
                            "rational query requires exact integers");
            return nullptr;
        }
        values[index] = PyLong_AsUnsignedLong(fields[index]);
        if (PyErr_Occurred() != nullptr) {
            return nullptr;
        }
    }
    if (values[0] > UINT16_MAX || values[1] > UINT8_MAX ||
        values[2] > max_octal_width ||
        values[3] > xor_rational_query::max_band ||
        values[4] > max_query_tail ||
        (values[multiplier_index] != 2 && values[multiplier_index] != 3)) {
        Py_RETURN_NONE;
    }
    xor_rational_query::Proposal proposal;
    try {
        if (!xor_rational_query::issue(
                static_cast<unsigned>(values[0]),
                static_cast<unsigned>(values[1]),
                static_cast<unsigned>(values[2]),
                static_cast<unsigned>(values[3]),
                static_cast<unsigned>(values[4]),
                static_cast<unsigned>(values[multiplier_index]), proposal)) {
            Py_RETURN_NONE;
        }
        PyObject *bands = xor_query_bands(proposal);
        if (bands == nullptr) {
            return nullptr;
        }
        if (proposal.bands[0].whole_size != 0U) {
            return Py_BuildValue(
                "(NIIIII)", bands, proposal.synchronized,
                proposal.source_digits, proposal.selected_actions,
                proposal.integer_digits, proposal.source_digit_divmods);
        }
        return Py_BuildValue("(NIIII)", bands, proposal.synchronized,
                             proposal.source_digits, proposal.selected_actions,
                             proposal.source_digit_divmods);
    } catch (...) {
        translate_exception(std::current_exception());
        return nullptr;
    }
}

PyMethodDef methods[] = {
    {
        "backward_radix_band",
        backward_radix_binding::call,
        METH_VARARGS,
        "Propose bounded backward radix digits and exact seam remainders.",
    },
    {
        "xor_e_query_action",
        xor_transcendental_binding::call<true, xor_query_bands,
                                         translate_exception>,
        METH_VARARGS,
        "Propose a bounded independently checked e source query.",
    },
    {
        "xor_affine_query_action",
        xor_affine_binding::call<xor_query_bands, translate_exception>,
        METH_VARARGS,
        "Propose a bounded independently checked affine-root query.",
    },
    {
        "xor_pi_query_action",
        xor_transcendental_binding::call<false, xor_query_bands,
                                         translate_exception>,
        METH_VARARGS,
        "Propose a bounded, independently checked pi source query.",
    },
    {
        "xor_root_query_action",
        xor_root_binding::call<xor_query_bands, translate_exception>,
        METH_VARARGS,
        "Issue bounded source-linked exact square-root XOR proposals.",
    },
    {
        "xor_rational_query_action",
        xor_rational_query_action,
        METH_VARARGS,
        "Issue bounded source-linked XOR rational query proposals.",
    },
    {
        "guarded_cartier_band",
        guarded_cartier_band,
        METH_VARARGS,
        "Source-bound marked Cartier readout.",
    },
    {
        "octal_word_action",
        octal_word_action,
        METH_VARARGS,
        "Compile a bounded packed octal receiving action.",
    },
    {
        "octal_word_selected_action",
        octal_word_selected_action,
        METH_VARARGS,
        "Compile one bounded packed octal receiving action.",
    },
    {
        "multiply_macro_profiled",
        multiply_macro_profiled,
        METH_VARARGS,
        "Bounded reflected multiply with spatial action accounting.",
    },
    {
        "add_laurent",
        add_laurent,
        METH_VARARGS,
        "Fold bounded weighted carry bands.",
    },
    {
        "multiply_front_profiled",
        multiply_front_profiled,
        METH_VARARGS,
        "Bounded reflected multiply with periodic front work.",
    },
    {
        "add_small_radix",
        add_small_radix,
        METH_VARARGS,
        "Exact Q3/Q5 packed bitplane endpoint.",
    },
    {
        "multiply",
        multiply,
        METH_VARARGS,
        "Compute a bounded diagonal endpoint.",
    },
    {"add", add, METH_VARARGS, "Compute a bounded causal pair field."},
    {
        "add_folded",
        add_folded,
        METH_VARARGS,
        "Compute a folded causal pair field.",
    },
    {
        "add_folded_joint4",
        add_folded_joint4,
        METH_VARARGS,
        "Compute a folded causal field using an admitted joint four-tick "
        "action.",
    },
    {
        "add_folded_width",
        add_folded_width,
        METH_VARARGS,
        "Compute a folded causal field and exact input-width work.",
    },
    {
        "add_folded_joint4_width",
        add_folded_joint4_width,
        METH_VARARGS,
        "Compute an admitted joint field and exact input-width work.",
    },
    {
        "guard98",
        guard98,
        METH_VARARGS,
        "Project the bounded conditional border guard.",
    },
    {
        "guard98_profile",
        guard98_profile,
        METH_VARARGS,
        "Project the conditional border guard with phase-action work.",
    },
    {
        "guard98_grammar",
        guard98_grammar,
        METH_VARARGS,
        "Project the conditional border guard on a compressed source grammar.",
    },
    {nullptr, nullptr, 0, nullptr},
};

PyModuleDef module = {
    PyModuleDef_HEAD_INIT,
    "_reverse_quotients",
    nullptr,
    -1,
    methods,
    nullptr,
    nullptr,
    nullptr,
    nullptr,
};

} // namespace

extern "C" PyObject *number_compiler_reverse_quotients_module_create() {
    return PyModule_Create(&module);
}
