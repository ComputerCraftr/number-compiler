#ifndef NUMBER_COMPILER_PERIODIC_ROTOR_BINDING_HPP
#define NUMBER_COMPILER_PERIODIC_ROTOR_BINDING_HPP

#include "packed_even_h.hpp"
#include "periodic_edge_sweep.hpp"
#include <Python.h>
#include <array>
#include <cstddef>
#include <cstdint>

namespace periodic_rotor_binding {
// The physical low exterior is zero. Four ordered steps under that inlet
// erase every admitted base-100 cell; this is checked at compile time.
constexpr bool zero_inlet_four_steps(unsigned factor) {
    if (reflected_multiply::packed_even_h::pair(0, 0, 10,
                                                static_cast<int>(factor))
            .cell != 0) {
        return false;
    }
    for (int initial = 0; initial < 100; ++initial) {
        int value = initial;
        for (unsigned step = 0; step < 4U; ++step) {
            value = reflected_multiply::packed_even_h::pair(
                        0, value, 10, static_cast<int>(factor))
                        .cell;
        }
        if (value != 0) {
            return false;
        }
    }
    return true;
}
static_assert(zero_inlet_four_steps(2U));
static_assert(zero_inlet_four_steps(5U));

struct ConeResult {
    bool used{};
    bool interrupted{};
    unsigned long long comparisons{};
    unsigned long long visits{};
};

inline ConeResult sweep_guarded_cones(
    std::array<std::uint8_t, 4096> &left, std::array<std::uint8_t, 4096> &right,
    const std::array<std::uint8_t, 32> &word, std::size_t left_size,
    std::size_t right_size, std::size_t word_size, unsigned span,
    unsigned rotation, int right_phase, unsigned factor) {
    ConeResult result;
    if (right_phase < 0 || static_cast<std::size_t>(right_phase) >= word_size) {
        return result;
    }
    const auto width = static_cast<std::size_t>(span);
    const auto left_prefix = left_size - width;
    const auto right_suffix = right_size - width;
    const auto phase = static_cast<std::size_t>(right_phase);
    for (std::size_t index = 0; index < width; ++index) {
        ++result.comparisons;
        if (left[left_prefix + index] != word[index % word_size]) {
            return result;
        }
        ++result.comparisons;
        if (right[index] != word[(phase + index) % word_size]) {
            return result;
        }
    }
    result.used = true;
    // These cells belong to the authenticated, non-overwritten fringe.
    // Zero remains zero under the physical zero exterior.
    std::size_t initial_zeroes = 0;
    while (initial_zeroes < left_prefix && left[initial_zeroes] == 0U) {
        ++initial_zeroes;
    }
    for (std::size_t step = 0; step < width; ++step) {
        const auto frontier = left_prefix + step;
        const auto temporal_shift = rotation * step;
        left[frontier] = word[(step + temporal_shift) % word_size];
        // At time step, floor(step/4) predecessor cells have received
        // a zero inlet for four steps and remain zero. Keep the moving
        // frontier, and supply that exact zero at the retained seam.
        const auto retired = initial_zeroes + (step / 4U);
        const auto active_left = frontier + 1U - retired;
        periodic_edge_sweep::sweep_with_inlet(left, retired, active_left, 0U,
                                              factor);
        result.visits += static_cast<unsigned long long>(active_left);
        const auto inlet =
            word[(phase + width - 1 + temporal_shift) % word_size];
        const auto active = right_suffix + step + 1;
        periodic_edge_sweep::sweep_with_inlet(right, width, active, inlet,
                                              factor);
        result.visits += static_cast<unsigned long long>(active);
        if ((step % 128U) == 127U && PyErr_CheckSignals() < 0) {
            result.interrupted = true;
            return result;
        }
    }
    return result;
}

inline PyObject *call(PyObject * /*unused*/, PyObject *args) {
    const char *left = nullptr, *right = nullptr, *word = nullptr;
    Py_ssize_t left_size = 0, right_size = 0, word_size = 0;
    int multiplier = 0, span = 0, right_phase = -1;
    const bool phase_supplied = PyTuple_Size(args) == 6;
    if (PyArg_ParseTuple(args, "y#y#y#ii|i:periodic_rotor_splice", &left,
                         &left_size, &right, &right_size, &word, &word_size,
                         &multiplier, &span, &right_phase) == 0) {
        return nullptr;
    }
    if ((multiplier != 2 && multiplier != 5) || span < 1 || span > 1024 ||
        word_size < 2 || word_size > 32 || left_size < span ||
        left_size > 2048 || right_size < span || right_size > 4096 - span) {
        PyErr_SetString(PyExc_ValueError, "invalid periodic rotor geometry");
        return nullptr;
    }
    const auto span_unsigned = static_cast<unsigned>(span);
    if ((span_unsigned & (span_unsigned - 1U)) != 0) {
        PyErr_SetString(PyExc_ValueError, "invalid periodic rotor geometry");
        return nullptr;
    }
    const auto factor = static_cast<unsigned>(multiplier);
    std::array<std::uint8_t, 32> input{}, next{}, output{};
    for (Py_ssize_t index = 0; index < word_size; ++index) {
        const auto pos = static_cast<std::size_t>(index);
        input[pos] = static_cast<std::uint8_t>(word[index]);
        if (input[pos] >= 100) {
            PyErr_SetString(PyExc_ValueError, "invalid periodic rotor cell");
            return nullptr;
        }
    }
    for (Py_ssize_t index = 0; index < word_size; ++index) {
        const auto pos = static_cast<std::size_t>(index);
        const auto previous =
            static_cast<std::size_t>((index + word_size - 1) % word_size);
        next[pos] =
            periodic_edge_sweep::cell(input[previous], input[pos], factor);
    }
    Py_ssize_t rotation = 0;
    unsigned long long witness_comparisons = 0;
    for (Py_ssize_t shift = 1; shift < word_size; ++shift) {
        bool match = true;
        bool distinct = false;
        for (Py_ssize_t index = 0; index < word_size; ++index) {
            const auto pos = static_cast<std::size_t>(index);
            const bool rotated =
                next[pos] ==
                input[static_cast<std::size_t>((index + shift) % word_size)];
            const bool changed = next[pos] != input[pos];
            witness_comparisons += 2;
            match = match && rotated;
            distinct = distinct || changed;
        }
        if (match && distinct) {
            rotation = shift;
            break;
        }
    }
    if (rotation == 0) {
        Py_RETURN_NONE;
    }
    // Binary composition of the witnessed rotation, plus the source halo phase.
    auto exponent = span_unsigned;
    auto power = static_cast<unsigned>(rotation);
    unsigned composed = 0, phase = 0;
    const auto period = static_cast<unsigned>(word_size);
    while (exponent != 0) {
        if ((exponent & 1U) != 0) {
            phase = (phase + power) % period;
            ++composed;
        }
        exponent >>= 1U;
        if (exponent != 0) {
            power = (power + power) % period;
            ++composed;
        }
    }
    phase = (phase + (span_unsigned % period)) % period;
    for (Py_ssize_t index = 0; index < word_size; ++index) {
        output[static_cast<std::size_t>(index)] =
            input[(static_cast<std::size_t>(index) + phase) % period];
    }
    std::array<std::uint8_t, 4096> lhs{}, rhs{};
    for (Py_ssize_t index = 0; index < left_size; ++index) {
        lhs[static_cast<std::size_t>(index)] =
            static_cast<std::uint8_t>(left[index]);
        if (lhs[static_cast<std::size_t>(index)] >= 100) {
            PyErr_SetString(PyExc_ValueError, "invalid left rotor fringe");
            return nullptr;
        }
    }
    for (Py_ssize_t index = 0; index < right_size; ++index) {
        rhs[static_cast<std::size_t>(index)] =
            static_cast<std::uint8_t>(right[index]);
        if (rhs[static_cast<std::size_t>(index)] >= 100) {
            PyErr_SetString(PyExc_ValueError, "invalid right rotor fringe");
            return nullptr;
        }
    }
    ConeResult cones;
    if (phase_supplied) {
        cones = sweep_guarded_cones(
            lhs, rhs, input, static_cast<std::size_t>(left_size),
            static_cast<std::size_t>(right_size),
            static_cast<std::size_t>(word_size), span_unsigned,
            static_cast<unsigned>(rotation), right_phase, factor);
        if (cones.interrupted) {
            return nullptr;
        }
    }
    if (!cones.used) {
        for (int step = 0; step < span; ++step) {
            periodic_edge_sweep::sweep(lhs, static_cast<std::size_t>(left_size),
                                       factor);
            periodic_edge_sweep::sweep(
                rhs, static_cast<std::size_t>(right_size + step + 1), factor);
            if ((step % 128) == 127 && PyErr_CheckSignals() < 0) {
                return nullptr;
            }
        }
    }
    const auto span_count = static_cast<unsigned long long>(span);
    const auto legacy_visits =
        (span_count * static_cast<unsigned long long>(left_size + right_size)) +
        ((span_count * (span_count + 1ULL)) / 2ULL);
    const auto visits = cones.used ? cones.visits : legacy_visits;
    if (phase_supplied) {
        return Py_BuildValue(
            "(y#y#y#iiiiKKiK)", reinterpret_cast<const char *>(lhs.data()),
            left_size, reinterpret_cast<const char *>(rhs.data() + span),
            right_size, reinterpret_cast<const char *>(output.data()),
            word_size, 1, span - 1, static_cast<int>(composed), span, visits,
            witness_comparisons, static_cast<int>(cones.used),
            cones.comparisons);
    }
    return Py_BuildValue(
        "(y#y#y#iiiiKK)", reinterpret_cast<const char *>(lhs.data()), left_size,
        reinterpret_cast<const char *>(rhs.data() + span), right_size,
        reinterpret_cast<const char *>(output.data()), word_size, 1, span - 1,
        static_cast<int>(composed), span, visits, witness_comparisons);
}
} // namespace periodic_rotor_binding
#endif
