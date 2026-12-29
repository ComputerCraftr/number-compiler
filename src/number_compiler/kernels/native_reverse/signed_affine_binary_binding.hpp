#ifndef NUMBER_COMPILER_SIGNED_AFFINE_BINARY_BINDING_HPP
#define NUMBER_COMPILER_SIGNED_AFFINE_BINARY_BINDING_HPP

#include "../native_common/certified_affine_root.hpp"
#include "../native_common/certified_root.hpp"
#include <Python.h>
#include <array>
#include <cstddef>
#include <cstdint>

namespace signed_affine_binary_binding {
namespace certified_root = number_compiler::native::certified_root;
namespace certified_affine_root =
    number_compiler::native::certified_affine_root;
constexpr unsigned kAffineWordBits = 64U;
constexpr int kAffineOutputBits = 64;
constexpr int kAffinePositionBound = 32;
constexpr int kAffineCoefficientBound = 15;
constexpr int kAffineByteBound = 255;
constexpr int kAffineArguments = 9;
constexpr int kAffineCountIndex = 8;
constexpr int kAffineStartIndex = 7;
constexpr int kAffineOffsetIndex = 6;
constexpr int kAffineIndexFive = 5;
struct RootInput {
    long numerator_part;
    long root_factor;
    long radicand;
    long denominator;
    unsigned magnitude;
    unsigned places;
    std::uint64_t scale;
};
struct RootOutput {
    std::uint64_t &floor;
    bool &exact;
    unsigned &steps;
    unsigned &trials;
    unsigned &operations;
    unsigned &anchors;
    unsigned &divisions;
    unsigned &division_chunks;
};
inline bool rational_root(RootInput input, RootOutput output) {
    const auto &[numerator_part, root_factor, radicand, denominator, magnitude,
                 places, scale] = input;
    const auto &[floor, exact, steps, trials, operations, anchors, divisions,
                 division_chunks] = output;

    if (root_factor != 0 || radicand != 0) {
        return false;
    }
    const std::uint64_t numerator =
        static_cast<std::uint64_t>(numerator_part) * magnitude * scale;
    floor = numerator / static_cast<std::uint64_t>(denominator);
    exact = numerator % static_cast<std::uint64_t>(denominator) == 0;
    divisions = 1;
    return true;
}
inline bool square_root(RootInput input, RootOutput output) {
    const auto &[numerator_part, root_factor, radicand, denominator, magnitude,
                 places, scale] = input;
    const auto &[floor, exact, steps, trials, operations, anchors, divisions,
                 division_chunks] = output;

    if (root_factor != 0 || radicand != 0 || numerator_part == 0 ||
        numerator_part * magnitude * magnitude > kAffineByteBound) {
        return false;
    }
    const auto numerator =
        static_cast<unsigned>(numerator_part * magnitude * magnitude);
    certified_root::Context root{
        numerator,
        static_cast<unsigned>(denominator),
        0U,
    };
    if (!certified_root::small_sqrt(
            root, numerator / static_cast<unsigned>(denominator), root.whole)) {
        return false;
    }
    root.radix = 2U;
    std::array<std::uint8_t, kAffinePositionBound> digits{};
    if (places != 0U && !certified_root::refine_exact(&root, places, digits)) {
        return false;
    }
    if (places == 0U) {
        floor = root.whole;
        exact = root.whole * root.whole * static_cast<unsigned>(denominator) ==
                numerator;
    } else {
        if (root.prefix[1] != 0U) {
            return false;
        }
        floor = root.prefix[0];
        exact = root.remainder[0] == 0U && root.remainder[1] == 0U;
    }
    steps = root.digit_steps;
    trials = root.trial_steps;
    operations = root.limb_ops;
    anchors = root.anchor_trials;
    divisions = 1;
    return true;
}
inline bool affine_root(RootInput input, RootOutput output) {
    const auto &[numerator_part, root_factor, radicand, denominator, magnitude,
                 places, scale] = input;
    const auto &[floor, exact, steps, trials, operations, anchors, divisions,
                 division_chunks] = output;

    if (root_factor != 1 || radicand == 0 ||
        numerator_part * magnitude > kAffineCoefficientBound ||
        radicand * magnitude * magnitude > kAffineByteBound ||
        denominator > kAffineCoefficientBound) {
        return false;
    }
    certified_affine_root::Context root{};
    if (!certified_affine_root::initialize(
            root, static_cast<unsigned long>(numerator_part * magnitude),
            static_cast<unsigned long>(radicand * magnitude * magnitude),
            static_cast<unsigned long>(denominator), 2U)) {
        return false;
    }
    std::array<std::uint8_t, kAffinePositionBound> digits{};
    if (!certified_affine_root::refine_exact(&root, places, digits)) {
        return false;
    }
    const auto &word = root.floors[places];
    if (word[1] != 0U || word[2] != 0U) {
        return false;
    }
    floor = word[0];
    exact = false;
    steps = root.root.digit_steps;
    trials = root.root.trial_steps;
    operations = root.root.limb_ops;
    anchors = root.root.anchor_trials;
    divisions = root.stats.divisions + 1U;
    division_chunks = root.stats.division_chunks;
    return true;
}
inline bool parse_fields(PyObject *args,
                         std::array<long, kAffineArguments> &values) {
    std::array<PyObject *, kAffineArguments> fields{};
    if (PyArg_ParseTuple(args, "OOOOOOOOO:signed_affine_binary", fields.data(),
                         &fields[1], &fields[2], &fields[3], &fields[4],
                         &fields[kAffineIndexFive], &fields[kAffineOffsetIndex],
                         &fields[kAffineStartIndex],
                         &fields[kAffineCountIndex]) == 0) {
        return false;
    }
    for (std::size_t index = 0; index < values.size(); ++index) {
        if (PyLong_CheckExact(fields[index]) == 0) {
            PyErr_SetString(PyExc_TypeError,
                            "binary source requires exact integers");
            return false;
        }
        values[index] = PyLong_AsLong(fields[index]);
        if (PyErr_Occurred() != nullptr) {
            return false;
        }
    }
    return true;
}
struct ApplyInput {
    long kind;
    RootInput root_input;
    RootOutput root_output;
};
inline bool apply_root(ApplyInput input) {
    if (input.kind == 0) {
        return rational_root(input.root_input, input.root_output);
    }
    if (input.kind == 1) {
        return square_root(input.root_input, input.root_output);
    }
    return affine_root(input.root_input, input.root_output);
}
inline PyObject *call(PyObject * /*unused*/, PyObject *args) {
    std::array<long, kAffineArguments> values{};
    if (!parse_fields(args, values)) {
        return nullptr;
    }
    const long kind = values[0];
    const long numerator_part = values[1];
    const long root_factor = values[2];
    const long radicand = values[3];
    const long denominator = values[4];
    const long gain = values[5];
    const long offset = values[6];
    const long start = values[7];
    const long count = values[8];
    const bool supported =
        ((gain == 1 && offset == 0) || (gain == -1 && offset == 4) ||
         (gain == 3 && offset == 0) || (gain == 2 && offset == -1) ||
         (gain == 5 && offset == -3));
    if (kind < 0 || kind > 2 || numerator_part < 0 ||
        numerator_part > kAffineByteBound || root_factor < 0 ||
        root_factor > kAffineByteBound || radicand < 0 ||
        radicand > kAffineByteBound || denominator < 1 ||
        denominator > kAffineByteBound || start < -kAffinePositionBound ||
        start > kAffinePositionBound || count < 1 ||
        count > kAffineOutputBits || start + count - 1 > kAffinePositionBound ||
        !supported) {
        Py_RETURN_NONE;
    }
    const auto places =
        static_cast<unsigned>(start + count - 1 > 0 ? start + count - 1 : 0);
    const auto magnitude = static_cast<unsigned>(gain < 0 ? -gain : gain);
    const std::uint64_t scale = std::uint64_t{1} << places;
    std::uint64_t floor = 0;
    bool exact = false;
    unsigned steps = 0;
    unsigned trials = 0;
    unsigned operations = 0;
    unsigned anchors = 0;
    unsigned divisions = 0;
    unsigned division_chunks = 0;
    const RootInput root_input{
        numerator_part, root_factor, radicand, denominator,
        magnitude,      places,      scale,
    };
    const RootOutput root_output{
        floor,      exact,   steps,     trials,
        operations, anchors, divisions, division_chunks,
    };
    const bool valid = apply_root({kind, root_input, root_output});
    if (!valid) {
        Py_RETURN_NONE;
    }

    const auto signed_floor =
        gain > 0 ? static_cast<std::int64_t>(floor)
                 : -static_cast<std::int64_t>(floor) - (exact ? 0 : 1);
    const auto value =
        signed_floor + (offset * static_cast<std::int64_t>(scale));
    if (value < 0) {
        Py_RETURN_NONE;
    }
    std::array<char, kAffineOutputBits> output{};
    for (long index = 0; index < count; ++index) {
        const auto shift =
            static_cast<unsigned>(static_cast<long>(places) - (start + index));
        output[static_cast<std::size_t>(index)] =
            shift >= kAffineWordBits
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
