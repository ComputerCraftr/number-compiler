#ifndef NUMBER_COMPILER_NATIVE_CF_TEMPORAL_MOD25_HPP
#define NUMBER_COMPILER_NATIVE_CF_TEMPORAL_MOD25_HPP

#include <Python.h>
#include <array>
#include <cstdint>

namespace number_compiler::cf_temporal {
constexpr int pow5_multiplier = 5;
constexpr int decimal_radix = 10;
constexpr int modulus_twenty_five = 25;
constexpr int temporal_identity_lift = modulus_twenty_five + 1;
constexpr int settled_maximum_width = 18;
constexpr int decimal_place_count = 19;

// Fixed-ring settled half-sheet terminal. The Python owner authenticates
// the exponent/cut and admits the complete tile before native dispatch.
using TemporalMatrix = std::array<unsigned, 4>;
using TemporalJet = std::array<int, 3>;

inline TemporalMatrix temporal_join(TemporalMatrix left, TemporalMatrix right) {
    return {
        ((left[0] * right[0]) + (left[1] * right[2])) % modulus_twenty_five,
        ((left[0] * right[1]) + (left[1] * right[3])) % modulus_twenty_five,
        ((left[2] * right[0]) + (left[3] * right[2])) % modulus_twenty_five,
        ((left[2] * right[1]) + (left[3] * right[3])) % modulus_twenty_five,
    };
}

inline int residue5(int value) {
    return ((value % pow5_multiplier) + pow5_multiplier) % pow5_multiplier;
}

inline TemporalMatrix temporal_change(TemporalMatrix matrix, TemporalJet jet) {
    return temporal_join(
        {
            static_cast<unsigned>(
                (temporal_identity_lift + (pow5_multiplier * jet[0])) %
                modulus_twenty_five),
            static_cast<unsigned>(pow5_multiplier * jet[1]),
            static_cast<unsigned>(pow5_multiplier * jet[2]),
            static_cast<unsigned>(
                (temporal_identity_lift - (pow5_multiplier * jet[0])) %
                modulus_twenty_five),
        },
        matrix);
}

template <typename Alphabet>
PyObject *settled_mod25_period(PyObject *args, const Alphabet &alphabet) {
    PyObject *source_object = nullptr;
    PyObject *cut_object = nullptr;
    PyObject *width_object = nullptr;
    PyObject *prefix_object = nullptr;
    if (PyArg_ParseTuple(args, "OOOO", &source_object, &cut_object,
                         &width_object, &prefix_object) == 0) {
        return nullptr;
    }
    if (!PyLong_CheckExact(source_object) || !PyLong_CheckExact(cut_object) ||
        !PyLong_CheckExact(width_object) || !PyLong_CheckExact(prefix_object)) {
        PyErr_SetString(PyExc_TypeError,
                        "temporal tile requires exact integers");
        return nullptr;
    }
    auto residue = PyLong_AsUnsignedLongLong(source_object);
    const auto cut = PyLong_AsUnsignedLong(cut_object);
    const auto width = PyLong_AsUnsignedLong(width_object);
    const auto prefix_rows = PyLong_AsUnsignedLong(prefix_object);
    if (PyErr_Occurred() != nullptr) {
        return nullptr;
    }
    if (cut < 4 || cut > settled_maximum_width || width == 0 || width > cut ||
        prefix_rows > (1U << (cut - 2))) {
        PyErr_SetString(PyExc_ValueError, "invalid settled temporal tile");
        return nullptr;
    }
    std::array<std::uint64_t, decimal_place_count> local_places{};
    local_places[0] = 1;
    std::uint64_t five_power = 1;
    for (unsigned index = 1; index <= cut; ++index) {
        local_places[index] = decimal_radix * local_places[index - 1];
        five_power *= pow5_multiplier;
    }
    const auto radix = local_places[cut];
    if (residue >= radix || residue % five_power != 0 ||
        (residue / five_power) % 4 != 1) {
        PyErr_SetString(PyExc_ValueError, "unsettled temporal residue");
        return nullptr;
    }
    const auto half = 1U << (cut - 3);
    const auto target = prefix_rows <= half ? prefix_rows : prefix_rows - half;
    TemporalMatrix full{1, 0, 0, 1};
    TemporalMatrix prefix = full;
    TemporalJet jet{0, 0, 0};
    TemporalJet prefix_jet = jet;
    int determinant = 1;
    for (unsigned row = 0; row < half; ++row) {
        if (row == target) {
            prefix = full;
            prefix_jet = jet;
        }
        const int sign = residue / local_places[cut - 1] < 5 ? 1 : -1;
        const int entry_00 = static_cast<int>(full[0]);
        const int entry_10 = static_cast<int>(full[2]);
        const int weight = sign * determinant;
        jet = {
            residue5(jet[0] - (weight * entry_00 * entry_10)),
            residue5(jet[1] + (weight * entry_00 * entry_00)),
            residue5(jet[2] - (weight * entry_10 * entry_10)),
        };
        auto value = residue / local_places[cut - width];
        auto remaining = width;
        if ((remaining % 2) != 0U) {
            const auto digit =
                static_cast<unsigned>(value / local_places[remaining - 1]);
            value %= local_places[remaining - 1];
            full = temporal_join(full, {digit + 1, 1, 1, 0});
            --remaining;
        }
        while (remaining != 0U) {
            remaining -= 2;
            const auto word = alphabet[value / local_places[remaining]];
            value %= local_places[remaining];
            full = temporal_join(full, {word.a, word.b, word.c, word.d});
        }
        if (width % 2 != 0U) {
            determinant = -determinant;
        }
        residue = pow5_multiplier * residue % radix;
    }
    if (target == half) {
        prefix = full;
        prefix_jet = jet;
    }
    const auto result = temporal_join(full, temporal_change(full, jet));
    unsigned joins = 2;
    if (prefix_rows > half) {
        prefix = temporal_join(full, temporal_change(prefix, prefix_jet));
        joins = 4;
    }
    return Py_BuildValue("((IIII)(IIII)I)", result[0], result[1], result[2],
                         result[3], prefix[0], prefix[1], prefix[2], prefix[3],
                         joins);
}

} // namespace number_compiler::cf_temporal

#endif
