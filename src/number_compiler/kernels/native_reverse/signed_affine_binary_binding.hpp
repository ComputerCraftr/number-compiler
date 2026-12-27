#ifndef NUMBER_COMPILER_SIGNED_AFFINE_BINARY_BINDING_HPP
#define NUMBER_COMPILER_SIGNED_AFFINE_BINARY_BINDING_HPP

#include "../native_common/certified_affine_root.hpp"
#include "../native_common/certified_root.hpp"
#include <Python.h>
#include <array>
#include <cstddef>
#include <cstdint>

namespace signed_affine_binary_binding {
inline PyObject *call(PyObject * /*unused*/, PyObject *args) {
    std::array<PyObject *, 9> fields{};
    if (PyArg_ParseTuple(args, "OOOOOOOOO:signed_affine_binary", fields.data(),
                         &fields[1], &fields[2], &fields[3], &fields[4],
                         &fields[5], &fields[6], &fields[7], &fields[8]) == 0) {
        return nullptr;
    }
    std::array<long, 9> values{};
    for (std::size_t index = 0; index < values.size(); ++index) {
        if (PyLong_CheckExact(fields[index]) == 0) {
            PyErr_SetString(PyExc_TypeError,
                            "binary source requires exact integers");
            return nullptr;
        }
        values[index] = PyLong_AsLong(fields[index]);
        if (PyErr_Occurred() != nullptr) {
            return nullptr;
        }
    }
    const long kind = values[0], numerator_part = values[1],
               root_factor = values[2], radicand = values[3],
               denominator = values[4];
    const long gain = values[5], offset = values[6], start = values[7],
               count = values[8];
    const bool supported =
        ((gain == 1 && offset == 0) || (gain == -1 && offset == 4) ||
         (gain == 3 && offset == 0) || (gain == 2 && offset == -1) ||
         (gain == 5 && offset == -3));
    if (kind < 0 || kind > 2 || numerator_part < 0 || numerator_part > 255 ||
        root_factor < 0 || root_factor > 255 || radicand < 0 ||
        radicand > 255 || denominator < 1 || denominator > 255 || start < -32 ||
        start > 32 || count < 1 || count > 64 || start + count - 1 > 32 ||
        !supported) {
        Py_RETURN_NONE;
    }
    const auto places =
        static_cast<unsigned>(start + count - 1 > 0 ? start + count - 1 : 0);
    const auto magnitude = static_cast<unsigned>(gain < 0 ? -gain : gain);
    const std::uint64_t scale = std::uint64_t{1} << places;
    std::uint64_t floor = 0;
    bool exact = false;
    unsigned steps = 0, trials = 0, operations = 0, anchors = 0;
    unsigned divisions = 0, division_chunks = 0;
    using namespace number_compiler::native;
    if (kind == 0) {
        if (root_factor != 0 || radicand != 0) {
            Py_RETURN_NONE;
        }
        const std::uint64_t numerator =
            static_cast<std::uint64_t>(numerator_part) * magnitude * scale;
        floor = numerator / static_cast<std::uint64_t>(denominator);
        exact = numerator % static_cast<std::uint64_t>(denominator) == 0;
        divisions = 1;
    } else if (kind == 1) {
        if (root_factor != 0 || radicand != 0 || numerator_part == 0 ||
            numerator_part * magnitude * magnitude > 255) {
            Py_RETURN_NONE;
        }
        const auto numerator =
            static_cast<unsigned>(numerator_part * magnitude * magnitude);
        certified_root::Context root{
            numerator,
            static_cast<unsigned>(denominator),
            0U,
        };
        if (!certified_root::small_sqrt(
                root, numerator / static_cast<unsigned>(denominator),
                root.whole)) {
            Py_RETURN_NONE;
        }
        root.radix = 2U;
        std::array<std::uint8_t, 32> digits{};
        if (places != 0U &&
            !certified_root::refine_exact(&root, places, digits)) {
            Py_RETURN_NONE;
        }
        if (places == 0U) {
            floor = root.whole;
            exact =
                root.whole * root.whole * static_cast<unsigned>(denominator) ==
                numerator;
        } else {
            if (root.prefix[1] != 0U) {
                Py_RETURN_NONE;
            }
            floor = root.prefix[0];
            exact = root.remainder[0] == 0U && root.remainder[1] == 0U;
        }
        steps = root.digit_steps;
        trials = root.trial_steps;
        operations = root.limb_ops;
        anchors = root.anchor_trials;
        divisions = 1;
    } else {
        if (root_factor != 1 || radicand == 0 ||
            numerator_part * magnitude > 15 ||
            radicand * magnitude * magnitude > 255 || denominator > 15) {
            Py_RETURN_NONE;
        }
        certified_affine_root::Context root{};
        if (!certified_affine_root::initialize(
                root, static_cast<unsigned long>(numerator_part * magnitude),
                static_cast<unsigned long>(radicand * magnitude * magnitude),
                static_cast<unsigned long>(denominator), 2U)) {
            Py_RETURN_NONE;
        }
        std::array<std::uint8_t, 32> digits{};
        if (!certified_affine_root::refine_exact(&root, places, digits)) {
            Py_RETURN_NONE;
        }
        const auto &word = root.floors[places];
        if (word[1] != 0U || word[2] != 0U) {
            Py_RETURN_NONE;
        }
        floor = word[0];
        exact = false;
        steps = root.root.digit_steps;
        trials = root.root.trial_steps;
        operations = root.root.limb_ops;
        anchors = root.root.anchor_trials;
        divisions = root.stats.divisions + 1U;
        division_chunks = root.stats.division_chunks;
    }
    const auto signed_floor =
        gain > 0 ? static_cast<std::int64_t>(floor)
                 : -static_cast<std::int64_t>(floor) - (exact ? 0 : 1);
    const auto value =
        signed_floor + (offset * static_cast<std::int64_t>(scale));
    if (value < 0) {
        Py_RETURN_NONE;
    }
    std::array<char, 64> output{};
    for (long index = 0; index < count; ++index) {
        const auto shift =
            static_cast<unsigned>(static_cast<long>(places) - (start + index));
        output[static_cast<std::size_t>(index)] =
            shift >= 64U
                ? 0
                : static_cast<char>(
                      (static_cast<std::uint64_t>(value) >> shift) & 1U);
    }
    return Py_BuildValue("(Kiy#IIIIII)", static_cast<unsigned long long>(floor),
                         static_cast<int>(exact), output.data(),
                         static_cast<Py_ssize_t>(count), steps, trials,
                         operations, anchors, divisions, division_chunks);
}
} // namespace signed_affine_binary_binding
#endif
