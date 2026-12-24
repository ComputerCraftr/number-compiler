#include "../native_common/module_init.h"
#include "c0_diagonal_aperture.hpp"
#include "c0_pointed_aperture.hpp"
#include "c0_suffix_residual.hpp"
#include "decimal_edges.hpp"
#include "open_period_fixed.hpp"
#include "packed_even_h.hpp"
#include "q19_birth64.hpp"
#include "raw_radix_faces.hpp"
#include "reflected_multiply_engine.hpp"
#include <Python.h>
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <new>
#include <string>
#include <string_view>

namespace {
constexpr std::uint8_t periodic_cell(int previous, int value, int multiplier) {
    const int divisor = 10 / multiplier;
    const int before = (multiplier * ((previous / 10) % divisor)) +
                       ((previous % 10) / divisor);
    const int first =
        (multiplier * ((value % 10) % divisor)) + ((previous / 10) / divisor);
    const int second =
        (multiplier * ((value / 10) % divisor)) + ((value % 10) / divisor);
    return static_cast<std::uint8_t>(
        (first / divisor) + (multiplier * (before % divisor)) +
        (10 * ((second / divisor) + (multiplier * (first % divisor)))));
}
// Exact circular base-100 H action. The input is a packed byte ring.
PyObject *periodic_h_batch(PyObject * /*unused*/, PyObject *args) {
    const char *data = nullptr;
    Py_ssize_t size = 0;
    int multiplier = 0;
    int steps = 0;
    if (PyArg_ParseTuple(args, "y#ii:periodic_h_batch", &data, &size,
                         &multiplier, &steps) == 0) {
        return nullptr;
    }
    if (size < 1 || size > 32 || (multiplier != 2 && multiplier != 5) ||
        steps < 0 || steps > 1024) {
        PyErr_SetString(PyExc_ValueError, "invalid periodic H batch geometry");
        return nullptr;
    }
    std::array<std::uint8_t, 32> current{};
    std::array<std::uint8_t, 32> next{};
    for (Py_ssize_t index = 0; index < size; ++index) {
        current[static_cast<std::size_t>(index)] =
            static_cast<std::uint8_t>(data[index]);
        if (current[static_cast<std::size_t>(index)] >= 100) {
            PyErr_SetString(PyExc_ValueError, "invalid periodic H cell");
            return nullptr;
        }
    }
    const auto initial = current;
    int executed = 0;
    int skipped = 0;
    bool searching = true;
    for (int step = 0; step < steps; ++step) {
        for (Py_ssize_t index = 0; index < size; ++index) {
            const auto idx = static_cast<std::size_t>(index);
            const int previous =
                current[static_cast<std::size_t>((index + size - 1) % size)];
            const int value = current[idx];
            next[idx] = periodic_cell(previous, value, multiplier);
        }
        current.swap(next);
        ++executed;
        if (searching) {
            for (Py_ssize_t shift = 0; shift < size; ++shift) {
                bool match = true;
                for (Py_ssize_t index = 0; index < size; ++index) {
                    if (current[static_cast<std::size_t>(index)] !=
                        initial[static_cast<std::size_t>((index + shift) %
                                                         size)]) {
                        match = false;
                        break;
                    }
                }
                if (match) {
                    const int period = step + 1;
                    const int turns = (steps - period) / period;
                    const auto offset = static_cast<Py_ssize_t>(
                        (static_cast<long long>(turns) * shift) % size);
                    for (Py_ssize_t index = 0; index < size; ++index) {
                        next[static_cast<std::size_t>(index)] =
                            current[static_cast<std::size_t>((index + offset) %
                                                             size)];
                    }
                    current.swap(next);
                    skipped = turns * period;
                    step += skipped;
                    searching = false;
                    break;
                }
            }
        }
        if ((executed % 128) == 0 && PyErr_CheckSignals() < 0) {
            return nullptr;
        }
    }
    auto *output = PyBytes_FromStringAndSize(
        reinterpret_cast<const char *>(current.data()), size);
    if (output == nullptr) {
        return nullptr;
    }
    return Py_BuildValue("Nii", output, executed, skipped);
}
// The issuer validates a bounded source period and both carry seams.
PyObject *open_period_fixed_point(PyObject * /*unused*/, PyObject *args) {
    unsigned long long numerator = 0, denominator = 0;
    unsigned int radix = 0, multiplier = 0;
    if (PyArg_ParseTuple(args, "KKII:open_period_fixed_point", &numerator,
                         &denominator, &radix, &multiplier) == 0) {
        return nullptr;
    }
    if (!((radix == 6 && (multiplier == 2 || multiplier == 3)) ||
          (radix == 10 && multiplier == 5) ||
          (radix == 14 && multiplier == 2))) {
        PyErr_SetString(PyExc_ValueError, "unsupported open-period family");
        return nullptr;
    }
    const auto result =
        open_period_fixed::check(numerator, denominator, radix, multiplier);
    return Py_BuildValue("(OIIII)", result.closed ? Py_True : Py_False,
                         result.source_digits, 0U, 0U, 0U);
}
// Bounded circular interior only; a native result is not source authority.
PyObject *packed_even_h_batch(PyObject * /*unused*/, PyObject *args) {
    const char *data = nullptr;
    Py_ssize_t size = 0;
    PyObject *radix_object = nullptr, *multiplier_object = nullptr;
    PyObject *steps_object = nullptr, *events_object = nullptr;
    if (PyArg_ParseTuple(args, "y#OOOO:packed_even_h_batch", &data, &size,
                         &radix_object, &multiplier_object, &steps_object,
                         &events_object) == 0) {
        return nullptr;
    }
    if (PyLong_CheckExact(radix_object) == 0 ||
        PyLong_CheckExact(multiplier_object) == 0 ||
        PyLong_CheckExact(steps_object) == 0 ||
        PyLong_CheckExact(events_object) == 0) {
        PyErr_SetString(PyExc_TypeError,
                        "packed even H geometry needs exact integers");
        return nullptr;
    }
    const long radix = PyLong_AsLong(radix_object);
    if (PyErr_Occurred() != nullptr) {
        return nullptr;
    }
    const long multiplier = PyLong_AsLong(multiplier_object);
    if (PyErr_Occurred() != nullptr) {
        return nullptr;
    }
    const long steps = PyLong_AsLong(steps_object);
    if (PyErr_Occurred() != nullptr) {
        return nullptr;
    }
    const long max_events = PyLong_AsLong(events_object);
    if (PyErr_Occurred() != nullptr) {
        return nullptr;
    }
    if (radix < 4 || radix > 16 || multiplier < 2 || multiplier > 16 ||
        steps < 0 || steps > 1024 || max_events < 0 || max_events > 8192) {
        PyErr_SetString(PyExc_ValueError, "invalid packed even H budget");
        return nullptr;
    }
    try {
        const auto result = reflected_multiply::packed_even_h_batch(
            std::string_view(data, static_cast<std::size_t>(size)),
            static_cast<int>(radix), static_cast<int>(multiplier),
            static_cast<std::size_t>(steps),
            static_cast<std::size_t>(max_events));
        return Py_BuildValue("y#y#", result.cells.data(),
                             static_cast<Py_ssize_t>(result.cells.size()),
                             result.ports.data(),
                             static_cast<Py_ssize_t>(result.ports.size()));
    } catch (const std::bad_alloc &) {
        return PyErr_NoMemory();
    } catch (const std::exception &error) {
        PyErr_SetString(PyExc_ValueError, error.what());
        return nullptr;
    }
}

// One exact two-tick response on a caller-issued finite digit window.
// No exterior is invented: the output is the strict interior. Port tokens,
// when requested, are in output spatial order and describe this pair only.
PyObject *open_even_h_pair(PyObject * /*unused*/, PyObject *args) {
    const char *data = nullptr;
    Py_ssize_t size = 0;
    PyObject *radix_object = nullptr, *multiplier_object = nullptr;
    PyObject *ports_object = nullptr;
    if (PyArg_ParseTuple(args, "y#OOO:open_even_h_pair", &data, &size,
                         &radix_object, &multiplier_object,
                         &ports_object) == 0) {
        return nullptr;
    }
    if (PyLong_CheckExact(radix_object) == 0 ||
        PyLong_CheckExact(multiplier_object) == 0 ||
        PyBool_Check(ports_object) == 0) {
        PyErr_SetString(PyExc_TypeError,
                        "open H requires exact radix, multiplier and bool");
        return nullptr;
    }
    const long radix = PyLong_AsLong(radix_object);
    if (PyErr_Occurred() != nullptr) {
        return nullptr;
    }
    const long multiplier = PyLong_AsLong(multiplier_object);
    if (PyErr_Occurred() != nullptr) {
        return nullptr;
    }
    if (radix < 4 || radix > 16 || radix % 2 != 0 || multiplier < 2 ||
        multiplier > radix || radix % multiplier != 0 || size < 3 ||
        size > 4098) {
        PyErr_SetString(PyExc_ValueError, "invalid open H window geometry");
        return nullptr;
    }
    for (Py_ssize_t index = 0; index < size; ++index) {
        if (static_cast<unsigned char>(data[index]) >= radix) {
            PyErr_SetString(PyExc_ValueError, "invalid open H source digit");
            return nullptr;
        }
    }
    try {
        std::string result;
        std::string ports;
        result.reserve(static_cast<std::size_t>(size - 2));
        const bool emit_ports = ports_object == Py_True;
        if (emit_ports) {
            ports.reserve(static_cast<std::size_t>(size - 2));
        }
        const int base = static_cast<int>(radix);
        const int mul = static_cast<int>(multiplier);
        const int divisor = base / mul;
        const auto digit = [data](Py_ssize_t index) {
            return static_cast<int>(static_cast<unsigned char>(data[index]));
        };
        const auto emit =
            [&](const reflected_multiply::packed_even_h::Pair &pair,
                bool high) {
                result.push_back(static_cast<char>(high ? pair.cell / base
                                                        : pair.cell % base));
                if (emit_ports) {
                    const auto &port = high ? pair.high : pair.low;
                    ports.push_back(static_cast<char>(
                        reflected_multiply::packed_even_h::token(port, mul,
                                                                 divisor)));
                }
            };
        Py_ssize_t index = 0;
        for (; index + 3 < size; index += 2) {
            const auto pair = reflected_multiply::packed_even_h::pair(
                digit(index) + (base * digit(index + 1)),
                digit(index + 2) + (base * digit(index + 3)), base, mul);
            emit(pair, false);
            emit(pair, true);
        }
        if (index + 2 < size) {
            const auto pair = reflected_multiply::packed_even_h::pair(
                digit(index) + (base * digit(index + 1)), digit(index + 2),
                base, mul);
            emit(pair, false);
        }
        return Py_BuildValue(
            "y#y#", result.data(), static_cast<Py_ssize_t>(result.size()),
            ports.data(), static_cast<Py_ssize_t>(ports.size()));
    } catch (const std::bad_alloc &) {
        return PyErr_NoMemory();
    }
}

// Bounded normalized finite chart; source and physical caps stay with caller.
PyObject *finite_even_h_batch_impl(PyObject *args, std::size_t max_cells) {
    const char *data = nullptr;
    Py_ssize_t size = 0;
    PyObject *radix_object = nullptr;
    PyObject *multiplier_object = nullptr;
    PyObject *pairs_object = nullptr;
    if (PyArg_ParseTuple(args, "y#OOO:finite_even_h_batch", &data, &size,
                         &radix_object, &multiplier_object,
                         &pairs_object) == 0) {
        return nullptr;
    }
    if (PyLong_CheckExact(radix_object) == 0 ||
        PyLong_CheckExact(multiplier_object) == 0 ||
        PyLong_CheckExact(pairs_object) == 0) {
        PyErr_SetString(PyExc_TypeError, "finite even H needs exact integers");
        return nullptr;
    }
    const long radix = PyLong_AsLong(radix_object);
    if (PyErr_Occurred() != nullptr) {
        return nullptr;
    }
    const long multiplier = PyLong_AsLong(multiplier_object);
    if (PyErr_Occurred() != nullptr) {
        return nullptr;
    }
    const long pairs = PyLong_AsLong(pairs_object);
    if (PyErr_Occurred() != nullptr) {
        return nullptr;
    }
    if (radix < 4 || radix > 16 || multiplier < 2 || multiplier > 16 ||
        pairs < 0 || pairs > 1024) {
        PyErr_SetString(PyExc_ValueError, "invalid finite even H budget");
        return nullptr;
    }
    try {
        const auto result = reflected_multiply::finite_even_h_batch(
            std::string_view(data, static_cast<std::size_t>(size)),
            static_cast<int>(radix), static_cast<int>(multiplier),
            static_cast<std::size_t>(pairs), max_cells);
        return Py_BuildValue("y#K", result.cells.data(),
                             static_cast<Py_ssize_t>(result.cells.size()),
                             static_cast<unsigned long long>(result.completed));
    } catch (const std::bad_alloc &) {
        return PyErr_NoMemory();
    } catch (const std::exception &error) {
        PyErr_SetString(PyExc_ValueError, error.what());
        return nullptr;
    }
}

PyObject *finite_even_h_batch(PyObject * /*unused*/, PyObject *args) {
    return finite_even_h_batch_impl(args, 32);
}

// Not connected to any physical query until a source owner reserves scratch.
PyObject *finite_even_h_wide_batch(PyObject * /*unused*/, PyObject *args) {
    return finite_even_h_batch_impl(args, 256);
}

PyObject *periodic_h_edges(PyObject * /*unused*/, PyObject *args) {
    const char *left = nullptr;
    const char *right = nullptr;
    Py_ssize_t left_size = 0, right_size = 0;
    int multiplier = 0, steps = 0;
    if (PyArg_ParseTuple(args, "y#y#ii:periodic_h_edges", &left, &left_size,
                         &right, &right_size, &multiplier, &steps) == 0) {
        return nullptr;
    }
    if (steps < 1 || steps > 1024 || left_size < steps || right_size < steps ||
        left_size > 2048 || right_size > 4096 - steps ||
        (multiplier != 2 && multiplier != 5)) {
        PyErr_SetString(PyExc_ValueError, "invalid periodic H edge geometry");
        return nullptr;
    }
    std::array<std::uint8_t, 4096> left_input{}, right_input{};
    for (Py_ssize_t index = 0; index < left_size; ++index) {
        left_input[static_cast<std::size_t>(index)] =
            static_cast<std::uint8_t>(left[index]);
        if (left_input[static_cast<std::size_t>(index)] >= 100) {
            PyErr_SetString(PyExc_ValueError, "invalid periodic H edge cell");
            return nullptr;
        }
    }
    for (Py_ssize_t index = 0; index < right_size; ++index) {
        right_input[static_cast<std::size_t>(index)] =
            static_cast<std::uint8_t>(right[index]);
        if (right_input[static_cast<std::size_t>(index)] >= 100) {
            PyErr_SetString(PyExc_ValueError, "invalid periodic H edge cell");
            return nullptr;
        }
    }
    const auto sweep = [multiplier](auto &cells, Py_ssize_t count) {
        for (auto index = count; index > 0; --index) {
            const auto pos = static_cast<std::size_t>(index - 1);
            cells[pos] = periodic_cell(pos == 0 ? 0 : cells[pos - 1],
                                       cells[pos], multiplier);
        }
    };
    for (int step = 0; step < steps; ++step) {
        // Descending updates read the predecessor before it is overwritten.
        sweep(left_input, left_size);
        sweep(right_input, right_size + step + 1);
        if ((step % 128) == 127 && PyErr_CheckSignals() < 0) {
            return nullptr;
        }
    }
    return Py_BuildValue(
        "y#y#", reinterpret_cast<const char *>(left_input.data()), left_size,
        reinterpret_cast<const char *>(right_input.data() + steps), right_size);
}
PyObject *multiply_impl(PyObject *args, int report_work) {
    const char *data = nullptr;
    Py_ssize_t size = 0;
    long long steps = 0;
    if (PyArg_ParseTuple(args, "s#L", &data, &size, &steps) == 0) {
        return nullptr;
    }
    if (size < 1 || size > 262144 || steps < 128 || steps > 8192) {
        PyErr_SetString(PyExc_ValueError,
                        "reflected multiply exceeds bounded geometry");
        return nullptr;
    }
    try {
        const auto result = reflected_multiply::nth(
            std::string(data, static_cast<std::size_t>(size)), 2, steps,
            "diagonal", 3);
        if (PyErr_CheckSignals() < 0) {
            return nullptr;
        }
        if (report_work == 3) {
            const auto &work = result.stats;
            return Py_BuildValue(
                "s#K(KKKKKKKKKKKKKKKKKKKKK)", result.digits.data(),
                static_cast<Py_ssize_t>(result.digits.size()),
                static_cast<unsigned long long>(work.word_updates),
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
        }
        if (report_work == 2) {
            return Py_BuildValue(
                "s#KKKKKK", result.digits.data(),
                static_cast<Py_ssize_t>(result.digits.size()),
                static_cast<unsigned long long>(result.stats.word_updates),
                static_cast<unsigned long long>(result.stats.front_columns),
                static_cast<unsigned long long>(result.stats.front_probes),
                static_cast<unsigned long long>(result.stats.train_columns),
                static_cast<unsigned long long>(
                    result.stats.train_words_skipped),
                static_cast<unsigned long long>(
                    result.stats.train_ready_lookups));
        }
        if (report_work == 1) {
            return Py_BuildValue(
                "s#K", result.digits.data(),
                static_cast<Py_ssize_t>(result.digits.size()),
                static_cast<unsigned long long>(result.stats.word_updates));
        }
        return Py_BuildValue("s#", result.digits.data(),
                             static_cast<Py_ssize_t>(result.digits.size()));
    } catch (const std::bad_alloc &) {
        return PyErr_NoMemory();
    } catch (const std::exception &error) {
        PyErr_SetString(PyExc_ValueError, error.what());
        return nullptr;
    }
}
PyObject *multiply(PyObject * /*unused*/, PyObject *args) {
    return multiply_impl(args, 0);
}
PyObject *multiply_profiled(PyObject * /*unused*/, PyObject *args) {
    return multiply_impl(args, 1);
}
PyObject *multiply_macro_profiled(PyObject * /*unused*/, PyObject *args) {
    return multiply_impl(args, 3);
}
PyObject *multiply_front_profiled(PyObject * /*unused*/, PyObject *args) {
    return multiply_impl(args, 2);
}
PyObject *cut_aperture_impl(PyObject *args, bool retain_source) {
    const char *data = nullptr;
    Py_ssize_t size = 0;
    int offset = 0, width = 0, phase = 0, halo = 0, pairs = 0, stop = 0;
    unsigned long long cap = 0;
    if (PyArg_ParseTuple(args, "y#iiiiiiK", &data, &size, &offset, &width,
                         &phase, &halo, &pairs, &stop, &cap) == 0) {
        return nullptr;
    }
    if (offset < 0 || width < 0 || phase < 0 || phase > 3 || halo < 0 ||
        pairs < 0 || stop < 0) {
        PyErr_SetString(PyExc_ValueError, "invalid C0 aperture coordinates");
        return nullptr;
    }
    try {
        const auto result = reflected_multiply::c0_pointed_aperture(
            std::string_view(data, static_cast<std::size_t>(size)),
            static_cast<std::size_t>(offset), static_cast<std::size_t>(width),
            phase == 0 || phase == 3, static_cast<std::size_t>(halo),
            static_cast<std::size_t>(pairs), static_cast<std::size_t>(stop),
            cap, retain_source);
        if (PyErr_CheckSignals() < 0) {
            return nullptr;
        }
        return Py_BuildValue("y#KK", result.cells.data(),
                             static_cast<Py_ssize_t>(result.cells.size()),
                             static_cast<unsigned long long>(result.literal),
                             static_cast<unsigned long long>(result.clipped));
    } catch (const std::bad_alloc &) {
        return PyErr_NoMemory();
    } catch (const std::exception &error) {
        PyErr_SetString(PyExc_ValueError, error.what());
        return nullptr;
    }
}

PyObject *cut_aperture(PyObject * /*unused*/, PyObject *args) {
    return cut_aperture_impl(args, false);
}

PyObject *cut_aperture_rail(PyObject * /*unused*/, PyObject *args) {
    return cut_aperture_impl(args, true);
}

PyObject *cut_diagonal_inlet(PyObject * /*unused*/, PyObject *args) {
    const char *data = nullptr, *support = nullptr;
    Py_ssize_t size = 0, support_size = 0;
    int ticks = 0, count = 0;
    unsigned long long cap = 0;
    if (PyArg_ParseTuple(args, "y#y#iiK", &data, &size, &support, &support_size,
                         &ticks, &count, &cap) == 0) {
        return nullptr;
    }
    try {
        const auto result = reflected_multiply::c0_diagonal::issue(
            std::string_view(data, static_cast<std::size_t>(size)),
            std::string_view(support, static_cast<std::size_t>(support_size)),
            ticks, count, cap);
        if (PyErr_CheckSignals() < 0) {
            return nullptr;
        }
        const auto &work = result.work;
        // y# maps a null pointer to None even for an empty byte payload.
        const char *payload = result.packed.empty() ? "" : result.packed.data();
        return Py_BuildValue("(y#O(KKKKKKKKK))", payload,
                             static_cast<Py_ssize_t>(result.packed.size()),
                             result.refused ? Py_True : Py_False,
                             static_cast<unsigned long long>(work.tiles),
                             static_cast<unsigned long long>(work.fringe),
                             static_cast<unsigned long long>(work.free_tiles),
                             static_cast<unsigned long long>(work.visits),
                             static_cast<unsigned long long>(work.reads),
                             static_cast<unsigned long long>(work.writes),
                             static_cast<unsigned long long>(work.represented),
                             static_cast<unsigned long long>(work.charged),
                             static_cast<unsigned long long>(work.peak_bits));
    } catch (const std::bad_alloc &) {
        return PyErr_NoMemory();
    } catch (const std::exception &error) {
        PyErr_SetString(PyExc_ValueError, error.what());
        return nullptr;
    }
}

PyObject *raw_radix_faces(PyObject * /*unused*/, PyObject *args) {
    const char *data = nullptr, *support = nullptr;
    Py_ssize_t size = 0, support_size = 0;
    int multiplier = 0, t0 = 0, s0 = 0, n0 = 0, u0 = 0, t1 = 0, s1 = 0, n1 = 0,
        u1 = 0;
    unsigned long long cap = 0;
    if (PyArg_ParseTuple(args, "y#y#iiiiiiiiiK", &data, &size, &support,
                         &support_size, &multiplier, &t0, &s0, &n0, &u0, &t1,
                         &s1, &n1, &u1, &cap) == 0) {
        return nullptr;
    }
    try {
        const auto result = reflected_multiply::raw_faces::issue(
            std::string_view(data, static_cast<std::size_t>(size)), multiplier,
            {{{t0, s0, n0, u0}, {t1, s1, n1, u1}}}, cap,
            std::string_view(support, static_cast<std::size_t>(support_size)));
        if (PyErr_CheckSignals() < 0) {
            return nullptr;
        }
        return Py_BuildValue(
            "(y#y#iiO(KKKKKK))", result.digits[0].data(),
            static_cast<Py_ssize_t>(result.digits[0].size()),
            result.digits[1].data(),
            static_cast<Py_ssize_t>(result.digits[1].size()), result.units[0],
            result.units[1], result.refused ? Py_True : Py_False,
            static_cast<unsigned long long>(result.work),
            static_cast<unsigned long long>(result.tiles),
            static_cast<unsigned long long>(result.fringe),
            static_cast<unsigned long long>(result.represented),
            static_cast<unsigned long long>(result.visits),
            static_cast<unsigned long long>(result.live_bytes));
    } catch (const std::bad_alloc &) {
        return PyErr_NoMemory();
    } catch (const std::exception &error) {
        PyErr_SetString(PyExc_ValueError, error.what());
        return nullptr;
    }
}

PyObject *suffix_residual(PyObject * /*unused*/, PyObject *args) {
    const char *data = nullptr;
    Py_ssize_t size = 0, offset = 0, max_cells = 0;
    Py_ssize_t current_start = 0, current_count = 0;
    Py_ssize_t previous_start = 0, previous_count = 0;
    int demand = 0, period = 0, quiet = 0;
    if (PyArg_ParseTuple(args, "y#iiinnnnnn", &data, &size, &demand, &period,
                         &quiet, &offset, &max_cells, &current_start,
                         &current_count, &previous_start,
                         &previous_count) == 0) {
        return nullptr;
    }
    if (size < 1 || demand < 1 || period < 1 || (quiet != 0 && quiet != 1) ||
        offset < 0 || max_cells < 0 ||
        max_cells > Py_ssize_t{8} * 1024 * 1024 || current_start < 0 ||
        current_count < 0 || previous_start < 0 || previous_count < 0) {
        PyErr_SetString(PyExc_ValueError, "invalid C0 suffix residual request");
        return nullptr;
    }
    try {
        const auto result = reflected_multiply::c0_suffix_residual(
            std::string_view(data, static_cast<std::size_t>(size)),
            static_cast<std::size_t>(demand), static_cast<std::size_t>(period),
            quiet != 0, static_cast<std::size_t>(offset),
            static_cast<std::uint64_t>(max_cells),
            static_cast<std::size_t>(current_start),
            static_cast<std::size_t>(current_count),
            static_cast<std::size_t>(previous_start),
            static_cast<std::size_t>(previous_count));
        if (PyErr_CheckSignals() < 0) {
            return nullptr;
        }
        return Py_BuildValue("(y#y#KKOII)", result.current.data(),
                             static_cast<Py_ssize_t>(result.current.size()),
                             result.previous.data(),
                             static_cast<Py_ssize_t>(result.previous.size()),
                             static_cast<unsigned long long>(result.transfers),
                             static_cast<unsigned long long>(result.cells),
                             result.refused ? Py_True : Py_False,
                             result.current_units, result.previous_units);
    } catch (const std::bad_alloc &) {
        return PyErr_NoMemory();
    } catch (const std::exception &error) {
        PyErr_SetString(PyExc_ValueError, error.what());
        return nullptr;
    }
}

PyObject *clipped_reflected(PyObject * /*unused*/, PyObject *args) {
    PyObject *packed = nullptr;
    Py_ssize_t offset = 0, cap = 0;
    int start = 0;
    if (PyArg_ParseTuple(args, "Onin", &packed, &offset, &start, &cap) == 0) {
        return nullptr;
    }
    if (!PyBytes_CheckExact(packed)) {
        PyErr_SetString(PyExc_TypeError,
                        "clipped reflected inlet must be immutable bytes");
        return nullptr;
    }
    if (offset < 0 || cap < 0) {
        PyErr_SetString(PyExc_ValueError, "invalid clipped reflected geometry");
        return nullptr;
    }
    char *data = nullptr;
    Py_ssize_t size = 0;
    if (PyBytes_AsStringAndSize(packed, &data, &size) < 0) {
        return nullptr;
    }
    try {
        const auto result = reflected_multiply::clipped_reflected(
            std::string_view(data, static_cast<std::size_t>(size)),
            static_cast<std::size_t>(offset), start,
            static_cast<std::uint64_t>(cap));
        if (PyErr_CheckSignals() < 0) {
            return nullptr;
        }
        return Py_BuildValue("(y#y#IIKKK)", result.current.data(),
                             static_cast<Py_ssize_t>(result.current.size()),
                             result.previous.data(),
                             static_cast<Py_ssize_t>(result.previous.size()),
                             result.units, result.previous_units,
                             static_cast<unsigned long long>(result.cells),
                             static_cast<unsigned long long>(result.tiles),
                             static_cast<unsigned long long>(result.faces));
    } catch (const std::bad_alloc &) {
        return PyErr_NoMemory();
    } catch (const std::exception &error) {
        PyErr_SetString(PyExc_ValueError, error.what());
        return nullptr;
    }
}

PyObject *advance_decimal_edges(PyObject * /*unused*/, PyObject *args) {
    const char *high_data = nullptr;
    const char *low_data = nullptr;
    Py_ssize_t high_size = 0;
    Py_ssize_t low_size = 0;
    int width = 0, ticks = 0, multiplier = 0, max_width = 0;
    if (PyArg_ParseTuple(args, "y#y#iiii", &high_data, &high_size, &low_data,
                         &low_size, &width, &ticks, &multiplier,
                         &max_width) == 0) {
        return nullptr;
    }
    if (high_size < 1 || high_size != low_size || width < 2 ||
        high_size > width / 2 || ticks < 0 || max_width < 0 ||
        (multiplier != 1 && multiplier != 2 && multiplier != 5)) {
        PyErr_SetString(PyExc_ValueError, "invalid decimal edge geometry");
        return nullptr;
    }
    constexpr int edge_width_limit = 262144;
    if (width > edge_width_limit || ticks > 8192) {
        return Py_BuildValue("OOiK", Py_None, Py_None, 0, 0ULL);
    }
    const auto high =
        std::string_view(high_data, static_cast<std::size_t>(high_size));
    const auto low =
        std::string_view(low_data, static_cast<std::size_t>(low_size));
    const auto digit = [](char cell) {
        return static_cast<unsigned char>(cell) <= 9;
    };
    if (high.front() == 0 || !std::ranges::all_of(high, digit) ||
        !std::ranges::all_of(low, digit)) {
        PyErr_SetString(PyExc_ValueError, "invalid decimal edge digits");
        return nullptr;
    }
    try {
        const auto result = decimal_edges::advance(
            high, low, static_cast<std::size_t>(width),
            static_cast<std::size_t>(ticks), multiplier,
            static_cast<std::size_t>(std::min(max_width, edge_width_limit)));
        if (PyErr_CheckSignals() < 0) {
            return nullptr;
        }
        const auto cells = static_cast<unsigned long long>(result.cells);
        if (result.width == 0) {
            return Py_BuildValue("OOiK", Py_None, Py_None, 0, cells);
        }
        return Py_BuildValue("y#y#iK", result.high.data() + result.high_offset,
                             static_cast<Py_ssize_t>(result.low.size()),
                             result.low.data(),
                             static_cast<Py_ssize_t>(result.low.size()),
                             static_cast<int>(result.width), cells);
    } catch (const std::bad_alloc &) {
        return PyErr_NoMemory();
    }
}

constexpr std::size_t terminal_depth_limit = 64;
using Cone = std::array<int, (2 * terminal_depth_limit) + 2>;

void advance_cone(Cone &digits, std::size_t size, std::size_t ticks) {
    for (std::size_t tick = 0; tick < ticks; ++tick) {
        const bool even = tick % 2 == 0;
        for (std::size_t end = size; end > 0; --end) {
            const std::size_t index = end - 1;
            const int west = index == 0 ? 0 : digits[index - 1];
            const int cell = digits[index];
            digits[index] = even ? (2 * (cell % 5)) + (west / 5)
                                 : (2 * (west % 5)) + (cell / 5);
        }
    }
}

PyObject *c0_terminal_border(PyObject * /*unused*/, PyObject *args) {
    const char *data = nullptr;
    Py_ssize_t length = 0;
    int depth = 0;
    if (PyArg_ParseTuple(args, "s#i", &data, &length, &depth) == 0) {
        return nullptr;
    }
    if (depth < 1 || static_cast<std::size_t>(depth) > terminal_depth_limit ||
        length < 1 || length > 1234) {
        PyErr_SetString(PyExc_ValueError, "invalid terminal C0 geometry");
        return nullptr;
    }
    const auto ticks = static_cast<std::size_t>(depth);
    const auto word = std::string_view(data, static_cast<std::size_t>(length));
    if (word.front() == '0' ||
        word.find_first_not_of("0123456789") != std::string_view::npos) {
        PyErr_SetString(PyExc_ValueError, "terminal C0 needs a decimal source");
        return nullptr;
    }
    const auto width = word.find_last_not_of('0') + 1;
    const std::size_t size = ticks + 2;
    if (width <= 2 * size) {
        Py_RETURN_NONE;
    }
    Cone lead{}, trail{};
    const std::size_t start = width - size;
    for (std::size_t index = 0; index < size; ++index) {
        lead[index] = word[index] - '0';
        trail[index] = word[start + index] - '0';
    }
    advance_cone(lead, size, ticks);
    advance_cone(trail, size + ticks, ticks);
    std::size_t left = 0, right = size + ticks - 1;
    while (left < ticks && lead[left] == 0) {
        ++left;
    }
    while (right > ticks + 1 && trail[right] == 0) {
        --right;
    }
    if (lead[left] == 0 || trail[right] == 0) {
        PyErr_SetString(PyExc_RuntimeError, "terminal C0 lost a support edge");
        return nullptr;
    }
    if (PyErr_CheckSignals() < 0) {
        return nullptr;
    }
    const bool reflected = ticks % 2 != 0;
    const int high = reflected ? (10 * trail[right]) + trail[right - 1]
                               : (10 * lead[left]) + lead[left + 1];
    const int tail = reflected ? (10 * lead[left + 1]) + lead[left]
                               : (10 * trail[right - 1]) + trail[right];
    const bool trailing_zero = tail % 2 != 0;
    const auto output_width =
        start + right - left + 1 + std::size_t(trailing_zero);
    const int low = trailing_zero ? 10 * (tail % 10) : tail;
    return Py_BuildValue("IiiI", static_cast<unsigned>(output_width), high, low,
                         static_cast<unsigned>(ticks * ((2 * size) + ticks)));
}

PyObject *q19_birth64_action(PyObject * /*unused*/, PyObject *args) {
    const char *data = nullptr;
    Py_ssize_t length = 0;
    if (PyArg_ParseTuple(args, "y#", &data, &length) == 0) {
        return nullptr;
    }
    try {
        auto result =
            q19_birth64::issue(std::string_view(data, std::size_t(length)));
        return PyBytes_FromStringAndSize(
            reinterpret_cast<const char *>(result.data()),
            Py_ssize_t(result.size()));
    } catch (const std::exception &error) {
        PyErr_SetString(PyExc_ValueError, error.what());
        return nullptr;
    }
}

PyObject *q19_birth64_search(PyObject * /*unused*/, PyObject *args) {
    const char *data = nullptr, *initial = nullptr;
    Py_ssize_t length = 0, initial_length = 0;
    int state = 0;
    if (PyArg_ParseTuple(args, "y#y#i", &data, &length, &initial,
                         &initial_length, &state) == 0) {
        return nullptr;
    }
    if (initial_length != 40 || state < 0 || state >= 20) {
        PyErr_SetString(PyExc_ValueError, "invalid Q19 initial action");
        return nullptr;
    }
    try {
        q19_birth64::Action action{};
        std::copy_n(reinterpret_cast<const std::uint8_t *>(initial),
                    action.size(), action.begin());
        auto result =
            q19_birth64::search(std::string_view(data, std::size_t(length)),
                                action, unsigned(state));
        PyObject *word = PyBytes_FromStringAndSize(
            reinterpret_cast<const char *>(result.action.data()),
            Py_ssize_t(result.action.size()));
        if (word == nullptr) {
            return nullptr;
        }
        PyObject *out = Py_BuildValue("(NIIIII)", word, unsigned(result.found),
                                      result.inspected, result.blocks,
                                      result.compositions, result.evaluations);
        return out;
    } catch (const std::exception &error) {
        PyErr_SetString(PyExc_ValueError, error.what());
        return nullptr;
    }
}

PyMethodDef methods[] = {
    {
        "q19_birth64_action",
        q19_birth64_action,
        METH_VARARGS,
        "Compile an ordered Q19 birth block.",
    },
    {
        "q19_birth64_search",
        q19_birth64_search,
        METH_VARARGS,
        "Search an ordered Q19 birth block.",
    },
    {
        "raw_radix_faces",
        raw_radix_faces,
        METH_VARARGS,
        "Contract fixed-coordinate radix faces.",
    },
    {
        "multiply_macro_profiled",
        multiply_macro_profiled,
        METH_VARARGS,
        "Bounded reflected multiply with spatial action accounting.",
    },
    {
        "advance_decimal_edges",
        advance_decimal_edges,
        METH_VARARGS,
        "Advance disjoint decimal edges while their carry guards hold.",
    },
    {
        "c0_terminal_border",
        c0_terminal_border,
        METH_VARARGS,
        "Read the terminal two-digit boundaries from two bounded cones.",
    },
    {
        "cut_aperture",
        cut_aperture,
        METH_VARARGS,
        "Acquire one bounded C0 receiving aperture.",
    },
    {
        "cut_aperture_rail",
        cut_aperture_rail,
        METH_VARARGS,
        "Acquire a bounded C0 source rail.",
    },
    {
        "cut_diagonal_inlet",
        cut_diagonal_inlet,
        METH_VARARGS,
        "Issue the bounded C0 inlet through exact mixed-radix carry faces.",
    },
    {
        "suffix_residual",
        suffix_residual,
        METH_VARARGS,
        "Evaluate a bounded, source-certified C0 suffix residual.",
    },
    {
        "clipped_reflected",
        clipped_reflected,
        METH_VARARGS,
        "Read a bounded, source-certified reflected C0 rail.",
    },
    {
        "multiply_front_profiled",
        multiply_front_profiled,
        METH_VARARGS,
        "Bounded reflected multiply with periodic front work.",
    },
    {
        "multiply_profiled",
        multiply_profiled,
        METH_VARARGS,
        "Bounded reflected multiply with dense word work.",
    },
    {
        "open_period_fixed_point",
        open_period_fixed_point,
        METH_VARARGS,
        "Check a bounded source period and fixed-point carry seams.",
    },
    {
        "open_even_h_pair",
        open_even_h_pair,
        METH_VARARGS,
        "Advance the exact interior of one bounded open even-radix window.",
    },
    {
        "finite_even_h_batch",
        finite_even_h_batch,
        METH_VARARGS,
        "Advance a bounded finite even-radix chart with zero exteriors.",
    },
    {
        "packed_even_h_batch",
        packed_even_h_batch,
        METH_VARARGS,
        "Advance a bounded packed even-radix ring with optional ordered ports.",
    },
    {
        "periodic_h_edges",
        periodic_h_edges,
        METH_VARARGS,
        "Advance two bounded periodic H boundary seams.",
    },
    {
        "periodic_h_batch",
        periodic_h_batch,
        METH_VARARGS,
        "Advance a bounded packed periodic H ring.",
    },
    {
        "finite_even_h_wide_batch",
        finite_even_h_wide_batch,
        METH_VARARGS,
        "Experimental bounded 256-cell chart; caller owns scratch admission.",
    },
    {"multiply", multiply, METH_VARARGS, "Bounded reflected multiply."},
    {nullptr, nullptr, 0, nullptr},
};
PyModuleDef module = {
    PyModuleDef_HEAD_INIT,
    "_reflected_multiply",
    nullptr,
    -1,
    methods,
    nullptr,
    nullptr,
    nullptr,
    nullptr,
};
} // namespace
extern "C" PyObject *number_compiler_reflected_multiply_module_create() {
    return PyModule_Create(&module);
}
