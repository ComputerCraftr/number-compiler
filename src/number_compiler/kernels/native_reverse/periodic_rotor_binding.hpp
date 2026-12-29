#ifndef NUMBER_COMPILER_PERIODIC_ROTOR_BINDING_HPP
#define NUMBER_COMPILER_PERIODIC_ROTOR_BINDING_HPP

#include "packed_even_h.hpp"
#include "periodic_edge_sweep.hpp"
#include <Python.h>
#include <array>
#include <cstddef>
#include <cstdint>

namespace periodic_rotor_binding {
constexpr int kRadix = 10;
constexpr int kCellRadix = 100;
constexpr unsigned kZeroInletSteps = 4U;
constexpr unsigned kDoubleMultiplier = 2U;
constexpr unsigned kFiveMultiplier = 5U;
constexpr std::size_t kFringeCapacity = 4096;
constexpr std::size_t kWordCapacity = 32;
constexpr int kMaxSpan = 1024;
constexpr Py_ssize_t kMaxLeftSize = 2048;
constexpr std::size_t kSignalInterval = 128;
constexpr Py_ssize_t kPhaseArgumentCount = 6;

using Fringe = std::array<std::uint8_t, kFringeCapacity>;
using Word = std::array<std::uint8_t, kWordCapacity>;

// The physical low exterior is zero. Four ordered steps under that inlet
// erase every admitted base-100 cell; this is checked at compile time.
constexpr bool zero_inlet_four_steps(unsigned factor) {
    if (reflected_multiply::packed_even_h::pair(
            {0, 0, kRadix, static_cast<int>(factor)})
            .cell != 0) {
        return false;
    }
    for (int initial = 0; initial < kCellRadix; ++initial) {
        int value = initial;
        for (unsigned step = 0; step < kZeroInletSteps; ++step) {
            value = reflected_multiply::packed_even_h::pair(
                        {0, value, kRadix, static_cast<int>(factor)})
                        .cell;
        }
        if (value != 0) {
            return false;
        }
    }
    return true;
}
static_assert(zero_inlet_four_steps(kDoubleMultiplier));
static_assert(zero_inlet_four_steps(kFiveMultiplier));

struct ConeResult {
    bool used{};
    bool interrupted{};
    unsigned long long comparisons{};
    unsigned long long visits{};
};

struct RotorInput {
    const char *left = nullptr;
    const char *right = nullptr;
    const char *word = nullptr;
    Py_ssize_t left_size = 0;
    Py_ssize_t right_size = 0;
    Py_ssize_t word_size = 0;
    int multiplier = 0;
    int span = 0;
    int right_phase = -1;
    bool phase_supplied = false;
};

struct RotorGeometry {
    std::size_t left_size{};
    std::size_t right_size{};
    std::size_t word_size{};
    unsigned span{};
    unsigned rotation{};
    int right_phase{};
    unsigned factor{};
};

struct RotorFringes {
    Fringe left{};
    Fringe right{};
};

struct RotorWitness {
    Word input{};
    Word output{};
    unsigned rotation{};
    unsigned composed{};
    unsigned long long comparisons{};
};

inline ConeResult sweep_guarded_cones(RotorFringes &fringes, const Word &word,
                                      const RotorGeometry &geometry) {
    ConeResult result;
    if (geometry.right_phase < 0 ||
        static_cast<std::size_t>(geometry.right_phase) >= geometry.word_size) {
        return result;
    }
    const auto width = static_cast<std::size_t>(geometry.span);
    const auto left_prefix = geometry.left_size - width;
    const auto right_suffix = geometry.right_size - width;
    const auto phase = static_cast<std::size_t>(geometry.right_phase);
    for (std::size_t index = 0; index < width; ++index) {
        ++result.comparisons;
        if (fringes.left[left_prefix + index] !=
            word[index % geometry.word_size]) {
            return result;
        }
        ++result.comparisons;
        if (fringes.right[index] !=
            word[(phase + index) % geometry.word_size]) {
            return result;
        }
    }
    result.used = true;
    // These cells belong to the authenticated, non-overwritten fringe.
    // Zero remains zero under the physical zero exterior.
    std::size_t initial_zeroes = 0;
    while (initial_zeroes < left_prefix && fringes.left[initial_zeroes] == 0U) {
        ++initial_zeroes;
    }
    for (std::size_t step = 0; step < width; ++step) {
        const auto frontier = left_prefix + step;
        const auto temporal_shift = geometry.rotation * step;
        fringes.left[frontier] =
            word[(step + temporal_shift) % geometry.word_size];
        // Only each completed block of four zero-inlet steps retires a cell.
        const auto retired = initial_zeroes + (step / kZeroInletSteps);
        const auto active_left = frontier + 1U - retired;
        periodic_edge_sweep::sweep_with_inlet(
            fringes.left, {retired, active_left, 0U, geometry.factor});
        result.visits += static_cast<unsigned long long>(active_left);
        const auto inlet =
            word[(phase + width - 1 + temporal_shift) % geometry.word_size];
        const auto active = right_suffix + step + 1;
        periodic_edge_sweep::sweep_with_inlet(
            fringes.right, {width, active, inlet, geometry.factor});
        result.visits += static_cast<unsigned long long>(active);
        if ((step % kSignalInterval) == (kSignalInterval - 1U) &&
            PyErr_CheckSignals() < 0) {
            result.interrupted = true;
            return result;
        }
    }
    return result;
}

inline bool parse_input(PyObject *args, RotorInput &input) {
    input.phase_supplied = PyTuple_Size(args) == kPhaseArgumentCount;
    if (PyArg_ParseTuple(args, "y#y#y#ii|i:periodic_rotor_splice", &input.left,
                         &input.left_size, &input.right, &input.right_size,
                         &input.word, &input.word_size, &input.multiplier,
                         &input.span, &input.right_phase) == 0) {
        return false;
    }
    if ((input.multiplier != static_cast<int>(kDoubleMultiplier) &&
         input.multiplier != static_cast<int>(kFiveMultiplier)) ||
        input.span < 1 || input.span > kMaxSpan || input.word_size < 2 ||
        input.word_size > static_cast<Py_ssize_t>(kWordCapacity) ||
        input.left_size < input.span || input.left_size > kMaxLeftSize ||
        input.right_size < input.span ||
        input.right_size >
            static_cast<Py_ssize_t>(kFringeCapacity) - input.span) {
        PyErr_SetString(PyExc_ValueError, "invalid periodic rotor geometry");
        return false;
    }
    const auto span = static_cast<unsigned>(input.span);
    if ((span & (span - 1U)) != 0) {
        PyErr_SetString(PyExc_ValueError, "invalid periodic rotor geometry");
        return false;
    }
    return true;
}

inline bool discover_witness(const RotorInput &source, RotorWitness &witness) {
    Word next{};
    for (Py_ssize_t index = 0; index < source.word_size; ++index) {
        const auto pos = static_cast<std::size_t>(index);
        witness.input[pos] = static_cast<std::uint8_t>(source.word[index]);
        if (witness.input[pos] >= kCellRadix) {
            PyErr_SetString(PyExc_ValueError, "invalid periodic rotor cell");
            return false;
        }
    }
    for (Py_ssize_t index = 0; index < source.word_size; ++index) {
        const auto pos = static_cast<std::size_t>(index);
        const auto previous = static_cast<std::size_t>(
            (index + source.word_size - 1) % source.word_size);
        next[pos] = periodic_edge_sweep::cell(
            witness.input[previous], witness.input[pos],
            static_cast<unsigned>(source.multiplier));
    }
    for (Py_ssize_t shift = 1; shift < source.word_size; ++shift) {
        bool match = true;
        bool distinct = false;
        for (Py_ssize_t index = 0; index < source.word_size; ++index) {
            const auto pos = static_cast<std::size_t>(index);
            const bool rotated =
                next[pos] == witness.input[static_cast<std::size_t>(
                                 (index + shift) % source.word_size)];
            const bool changed = next[pos] != witness.input[pos];
            witness.comparisons += 2;
            match = match && rotated;
            distinct = distinct || changed;
        }
        if (match && distinct) {
            witness.rotation = static_cast<unsigned>(shift);
            break;
        }
    }
    return true;
}

inline void compose_witness(const RotorInput &source, RotorWitness &witness) {
    // Binary composition of the witnessed rotation, plus the source halo phase.
    auto exponent = static_cast<unsigned>(source.span);
    auto power = witness.rotation;
    unsigned phase = 0;
    const auto period = static_cast<unsigned>(source.word_size);
    while (exponent != 0) {
        if ((exponent & 1U) != 0) {
            phase = (phase + power) % period;
            ++witness.composed;
        }
        exponent >>= 1U;
        if (exponent != 0) {
            power = (power + power) % period;
            ++witness.composed;
        }
    }
    phase = (phase + (static_cast<unsigned>(source.span) % period)) % period;
    for (Py_ssize_t index = 0; index < source.word_size; ++index) {
        const auto pos = static_cast<std::size_t>(index);
        witness.output[pos] = witness.input[(pos + phase) % period];
    }
}

inline bool load_fringe(const char *source, Py_ssize_t size, Fringe &target,
                        const char *error) {
    for (Py_ssize_t index = 0; index < size; ++index) {
        const auto pos = static_cast<std::size_t>(index);
        target[pos] = static_cast<std::uint8_t>(source[index]);
        if (target[pos] >= kCellRadix) {
            PyErr_SetString(PyExc_ValueError, error);
            return false;
        }
    }
    return true;
}

inline bool sweep_legacy(RotorFringes &fringes, const RotorInput &source) {
    const auto factor = static_cast<unsigned>(source.multiplier);
    for (int step = 0; step < source.span; ++step) {
        periodic_edge_sweep::sweep(
            fringes.left, static_cast<std::size_t>(source.left_size), factor);
        periodic_edge_sweep::sweep(
            fringes.right,
            static_cast<std::size_t>(source.right_size + step + 1), factor);
        if ((static_cast<std::size_t>(step) % kSignalInterval) ==
                (kSignalInterval - 1U) &&
            PyErr_CheckSignals() < 0) {
            return false;
        }
    }
    return true;
}

inline PyObject *call(PyObject * /*unused*/, PyObject *args) {
    RotorInput source;
    if (!parse_input(args, source)) {
        return nullptr;
    }
    RotorWitness witness;
    if (!discover_witness(source, witness)) {
        return nullptr;
    }
    if (witness.rotation == 0) {
        Py_RETURN_NONE;
    }
    compose_witness(source, witness);
    RotorFringes fringes;
    if (!load_fringe(source.left, source.left_size, fringes.left,
                     "invalid left rotor fringe") ||
        !load_fringe(source.right, source.right_size, fringes.right,
                     "invalid right rotor fringe")) {
        return nullptr;
    }
    ConeResult cones;
    if (source.phase_supplied) {
        const RotorGeometry geometry{
            static_cast<std::size_t>(source.left_size),
            static_cast<std::size_t>(source.right_size),
            static_cast<std::size_t>(source.word_size),
            static_cast<unsigned>(source.span),
            witness.rotation,
            source.right_phase,
            static_cast<unsigned>(source.multiplier),
        };
        cones = sweep_guarded_cones(fringes, witness.input, geometry);
        if (cones.interrupted) {
            return nullptr;
        }
    }
    if (!cones.used && !sweep_legacy(fringes, source)) {
        return nullptr;
    }
    const auto span_count = static_cast<unsigned long long>(source.span);
    const auto legacy_visits =
        (span_count * static_cast<unsigned long long>(source.left_size +
                                                      source.right_size)) +
        ((span_count * (span_count + 1ULL)) / 2ULL);
    const auto visits = cones.used ? cones.visits : legacy_visits;
    if (source.phase_supplied) {
        return Py_BuildValue(
            "(y#y#y#iiiiKKiK)",
            reinterpret_cast<const char *>(fringes.left.data()),
            source.left_size,
            reinterpret_cast<const char *>(fringes.right.data() + source.span),
            source.right_size,
            reinterpret_cast<const char *>(witness.output.data()),
            source.word_size, 1, source.span - 1,
            static_cast<int>(witness.composed), source.span, visits,
            witness.comparisons, static_cast<int>(cones.used),
            cones.comparisons);
    }
    return Py_BuildValue(
        "(y#y#y#iiiiKK)", reinterpret_cast<const char *>(fringes.left.data()),
        source.left_size,
        reinterpret_cast<const char *>(fringes.right.data() + source.span),
        source.right_size,
        reinterpret_cast<const char *>(witness.output.data()), source.word_size,
        1, source.span - 1, static_cast<int>(witness.composed), source.span,
        visits, witness.comparisons);
}
} // namespace periodic_rotor_binding
#endif
