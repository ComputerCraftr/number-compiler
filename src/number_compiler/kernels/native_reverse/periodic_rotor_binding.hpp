#ifndef NUMBER_COMPILER_PERIODIC_ROTOR_BINDING_HPP
#define NUMBER_COMPILER_PERIODIC_ROTOR_BINDING_HPP

#include "periodic_edge_sweep.hpp"
#include <Python.h>
#include <array>
#include <cstddef>
#include <cstdint>

namespace periodic_rotor_binding {
inline PyObject *call(PyObject * /*unused*/, PyObject *args) {
    const char *left = nullptr, *right = nullptr, *word = nullptr;
    Py_ssize_t left_size = 0, right_size = 0, word_size = 0;
    int multiplier = 0, span = 0;
    if (PyArg_ParseTuple(args, "y#y#y#ii:periodic_rotor_splice", &left,
                         &left_size, &right, &right_size, &word, &word_size,
                         &multiplier, &span) == 0) {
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
    for (int step = 0; step < span; ++step) {
        periodic_edge_sweep::sweep(lhs, static_cast<std::size_t>(left_size),
                                   factor);
        periodic_edge_sweep::sweep(
            rhs, static_cast<std::size_t>(right_size + step + 1), factor);
        if ((step % 128) == 127 && PyErr_CheckSignals() < 0) {
            return nullptr;
        }
    }
    const auto span_count = static_cast<unsigned long long>(span);
    const auto visits =
        (span_count * static_cast<unsigned long long>(left_size + right_size)) +
        ((span_count * (span_count + 1ULL)) / 2ULL);
    return Py_BuildValue(
        "(y#y#y#iiiiKK)", reinterpret_cast<const char *>(lhs.data()), left_size,
        reinterpret_cast<const char *>(rhs.data() + span), right_size,
        reinterpret_cast<const char *>(output.data()), word_size, 1, span - 1,
        static_cast<int>(composed), span, visits, witness_comparisons);
}
} // namespace periodic_rotor_binding
#endif
