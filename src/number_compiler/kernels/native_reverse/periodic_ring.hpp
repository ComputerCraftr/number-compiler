#ifndef NUMBER_COMPILER_PERIODIC_RING_HPP
#define NUMBER_COMPILER_PERIODIC_RING_HPP
#include "periodic_edge_sweep.hpp"
#include <Python.h>
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>

namespace periodic_ring {
inline constexpr int capacity = 32;
using Ring = std::array<std::uint8_t, capacity>;

// The binding checks 0 < count <= capacity before entering either loop.
inline void advance(Ring &current, Ring &next, std::size_t count,
                    unsigned multiplier) {
    for (std::size_t index = 0; index < count; ++index) {
        next[index] = periodic_edge_sweep::cell(
            current[(index + count - 1) % count], current[index], multiplier);
    }
    current.swap(next);
}

// Use the least matching rotation, including for nonprimitive words.
inline std::size_t rotation(const Ring &current, const Ring &initial,
                            std::size_t count) {
    for (std::size_t shift = 0; shift < count; ++shift) {
        std::size_t index = 0;
        while (index < count &&
               current[index] == initial[(index + shift) % count]) {
            ++index;
        }
        if (index == count) {
            return shift;
        }
    }
    return count;
}
constexpr int step_limit = 1024;
constexpr int half_radix = 5;
constexpr int cell_radix = 100;
constexpr int signal_stride = 128;

// Exact circular base-100 H action. The input is a packed byte ring.
inline PyObject *periodic_h_batch(PyObject * /*unused*/, PyObject *args) {
    const char *data = nullptr;
    Py_ssize_t size = 0;
    int multiplier = 0;
    int steps = 0;
    if (PyArg_ParseTuple(args, "y#ii:periodic_h_batch", &data, &size,
                         &multiplier, &steps) == 0) {
        return nullptr;
    }
    if (size < 1 || size > capacity ||
        (multiplier != 2 && multiplier != half_radix) || steps < 0 ||
        steps > step_limit) {
        PyErr_SetString(PyExc_ValueError, "invalid periodic H batch geometry");
        return nullptr;
    }
    Ring current{};
    Ring next{};
    for (Py_ssize_t index = 0; index < size; ++index) {
        current[static_cast<std::size_t>(index)] =
            static_cast<std::uint8_t>(data[index]);
        if (current[static_cast<std::size_t>(index)] >= cell_radix) {
            PyErr_SetString(PyExc_ValueError, "invalid periodic H cell");
            return nullptr;
        }
    }
    const auto count = static_cast<std::size_t>(size);
    const auto initial = current;
    int executed = 0;
    int skipped = 0;
    bool searching = true;
    for (int step = 0; step < steps; ++step) {
        advance(current, next, count, static_cast<unsigned>(multiplier));
        ++executed;
        if (searching) {
            const auto shift = rotation(current, initial, count);
            if (shift < count) {
                const int period = step + 1;
                const int turns = (steps - period) / period;
                const auto offset =
                    (static_cast<std::size_t>(turns) * shift) % count;
                std::rotate(current.begin(),
                            current.begin() +
                                static_cast<std::ptrdiff_t>(offset),
                            current.begin() + size);
                skipped = turns * period;
                step += skipped;
                searching = false;
            }
        }
        if ((executed % signal_stride) == 0 && PyErr_CheckSignals() < 0) {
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
} // namespace periodic_ring
#endif
