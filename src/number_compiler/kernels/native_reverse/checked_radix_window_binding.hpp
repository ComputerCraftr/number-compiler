#ifndef NUMBER_COMPILER_CHECKED_RADIX_WINDOW_BINDING_HPP
#define NUMBER_COMPILER_CHECKED_RADIX_WINDOW_BINDING_HPP

#include "../native_common/certified_pi.hpp"
#include "../native_common/python_unsigned_limbs.hpp"
#include "open_even_h.hpp"
#include "periodic_h_response.hpp"
#include <Python.h>
#include <bit>
#include <cstddef>
#include <limits>
#include <new>
#include <span>
#include <string>
#include <utility>

namespace checked_radix_window_binding {
// One explicitly fixed-width reversal. The caller authenticates the source,
// marker, work and state limits; this entry checks its own machine bounds.
inline PyObject *marked_fixed_step(PyObject * /*unused*/, PyObject *args) {
    PyObject *value_object = nullptr;
    PyObject *base_object = nullptr;
    PyObject *factor_object = nullptr;
    PyObject *width_object = nullptr;
    if (PyArg_ParseTuple(args, "OOOO:marked_fixed_step", &value_object,
                         &base_object, &factor_object, &width_object) == 0) {
        return nullptr;
    }
    if (!PyLong_CheckExact(value_object) || !PyLong_CheckExact(base_object) ||
        !PyLong_CheckExact(factor_object) || !PyLong_CheckExact(width_object)) {
        PyErr_SetString(PyExc_TypeError,
                        "marked inputs must be exact integers");
        return nullptr;
    }
    const auto value = PyLong_AsUnsignedLongLong(value_object);
    if (PyErr_Occurred() != nullptr) {
        return nullptr;
    }
    const auto radix = PyLong_AsLong(base_object);
    const auto multiplier = PyLong_AsLong(factor_object);
    const auto width = PyLong_AsLong(width_object);
    if (PyErr_Occurred() != nullptr) {
        return nullptr;
    }
    constexpr long max_radix = 16;
    constexpr long max_width = 63;
    if (radix < 2 || radix > max_radix || multiplier < 2 ||
        multiplier >= radix || width < 1 || width > max_width) {
        PyErr_SetString(PyExc_ValueError, "invalid marked fixed geometry");
        return nullptr;
    }
    constexpr auto limit = std::numeric_limits<unsigned long long>::max();
    auto remaining = value;
    unsigned long long reversed = 0;
    const auto base = static_cast<unsigned long long>(radix);
    for (long position = 0; position < width; ++position) {
        const auto digit = remaining % base;
        remaining /= base;
        if (reversed > (limit - digit) / base) {
            PyErr_SetString(PyExc_OverflowError, "marked reversal overflow");
            return nullptr;
        }
        reversed = (reversed * base) + digit;
    }
    const auto factor = static_cast<unsigned long long>(multiplier);
    if (remaining != 0 || reversed > limit / factor) {
        PyErr_SetString(PyExc_OverflowError, "marked source exceeds its width");
        return nullptr;
    }
    return PyLong_FromUnsignedLongLong(reversed * factor);
}

template <typename T> struct Geometry {
    T radix;
    T multiplier;
    T width;
    T steps;

    bool admitted() const {
        constexpr T max_radix = 16;
        constexpr T max_width = 4098;
        return radix >= 4 && radix <= max_radix && radix % 2 == 0 &&
               multiplier >= 2 && multiplier <= radix &&
               radix % multiplier == 0 && width >= 3 && width <= max_width &&
               steps >= 1 && steps <= (width - 1) / 2;
    }
};
inline std::size_t zero_prefix(const std::string &window, bool compact) {
    if (!compact) {
        return 0;
    }
    const auto nonzero = window.find_first_not_of('\0');
    return nonzero == std::string::npos ? window.size() : nonzero;
}
template <typename T>
inline PyObject *
emit(number_compiler::native::certified_pi::Word word, Geometry<T> geometry,
     unsigned source_cost = 0,
     const number_compiler::native::certified_pi::Stats *source_stats = nullptr,
     bool compact = false, bool periodic = false) {
    const auto [radix, multiplier, width, steps] = geometry;
    const auto temporal_pairs = static_cast<unsigned>(steps);
    try {
        std::string window(static_cast<std::size_t>(width), '\0');
        number_compiler::native::certified_pi::Stats stats{};
        number_compiler::native::certified_pi::extract_digits(
            word, static_cast<unsigned>(radix),
            std::span<char>(window.data(), window.size()), stats);
        auto prefix = zero_prefix(window, compact);
        std::string cropped = window.substr(prefix);
        periodic_h_response::Work period_work{};
        const bool composed =
            periodic && compact &&
            periodic_h_response::compose(
                window, {prefix, temporal_pairs}, static_cast<int>(radix),
                static_cast<int>(multiplier), cropped, period_work);
        unsigned packed_pairs = period_work.cell_checks;
        if (composed) {
            prefix -= temporal_pairs;
        } else if (cropped.empty() &&
                   prefix >= std::size_t{2} * temporal_pairs) {
            // The authenticated finite aperture is all zero, and the H
            // image of zero is zero. No packed pair is visited.
            prefix -= std::size_t{2} * temporal_pairs;
        } else {
            for (unsigned step = 0; step < temporal_pairs; ++step) {
                if (prefix == 0U) {
                    auto response =
                        open_even_h::apply(cropped, static_cast<int>(radix),
                                           static_cast<int>(multiplier), false);
                    packed_pairs += response.pairs;
                    cropped = std::move(response.digits);
                    continue;
                }
                const auto boundary = prefix >= 2U ? 2U : prefix;
                if (cropped.empty() && boundary == 2U) {
                    prefix -= 2U;
                    continue;
                }
                std::string input(boundary, '\0');
                input += cropped;
                prefix -= boundary;
                auto response =
                    open_even_h::apply(input, static_cast<int>(radix),
                                       static_cast<int>(multiplier), false);
                packed_pairs += response.pairs;
                cropped = std::move(response.digits);
            }
        }
        cropped.insert(0, prefix, '\0');
        PyObject *quotient =
            number_compiler::native::write_unsigned_limbs(word);
        if (quotient == nullptr) {
            return nullptr;
        }
#if PY_VERSION_HEX >= 0x030D0000
        // These count Python method callbacks, not CPython C-API transfers.
        constexpr unsigned python_transfer_callbacks = 0;
#else
        const unsigned python_transfer_callbacks =
            source_stats == nullptr ? 2U : 1U;
#endif
        if (periodic) {
            if (source_stats != nullptr) {
                Py_DECREF(quotient);
                PyErr_SetString(PyExc_ValueError,
                                "periodic source statistics are unsupported");
                return nullptr;
            }
            return Py_BuildValue(
                "(y#Ny#IIIIIIIIII)", window.data(),
                static_cast<Py_ssize_t>(window.size()), quotient,
                cropped.data(), static_cast<Py_ssize_t>(cropped.size()),
                stats.divisions, stats.division_chunks, packed_pairs,
                python_transfer_callbacks, period_work.prefix_scans,
                period_work.period_scans, period_work.cell_checks,
                period_work.skipped_pairs, period_work.compositions,
                period_work.cropped_digits);
        }
        if (source_stats != nullptr) {
            return Py_BuildValue(
                "(y#Ny#IIIIIII)", window.data(),
                static_cast<Py_ssize_t>(window.size()), quotient,
                cropped.data(), static_cast<Py_ssize_t>(cropped.size()),
                stats.divisions, stats.division_chunks, packed_pairs,
                python_transfer_callbacks, source_cost, source_stats->divisions,
                source_stats->division_chunks);
        }
        return Py_BuildValue(
            "(y#Ny#IIII)", window.data(),
            static_cast<Py_ssize_t>(window.size()), quotient, cropped.data(),
            static_cast<Py_ssize_t>(cropped.size()), stats.divisions,
            stats.division_chunks, packed_pairs, python_transfer_callbacks);
    } catch (const std::bad_alloc &) {
        return PyErr_NoMemory();
    }
}
inline PyObject *call_impl(PyObject *args, bool periodic) {
    PyObject *encoded = nullptr;
    PyObject *radix_object = nullptr;
    PyObject *multiplier_object = nullptr;
    PyObject *width_object = nullptr;
    PyObject *steps_object = nullptr;
    PyObject *compact_object = nullptr;
    if (PyArg_ParseTuple(args, "OOOO|OO:checked_radix_window", &encoded,
                         &radix_object, &multiplier_object, &width_object,
                         &steps_object, &compact_object) == 0) {
        return nullptr;
    }
    if (PyLong_CheckExact(encoded) == 0 ||
        PyLong_CheckExact(radix_object) == 0 ||
        PyLong_CheckExact(multiplier_object) == 0 ||
        PyLong_CheckExact(width_object) == 0) {
        PyErr_SetString(PyExc_TypeError,
                        "checked window requires exact integers");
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
    const long width = PyLong_AsLong(width_object);
    if (PyErr_Occurred() != nullptr) {
        return nullptr;
    }
    long steps = 1;
    if (compact_object != nullptr && !PyBool_Check(compact_object)) {
        PyErr_SetString(PyExc_TypeError, "compact window must be bool");
        return nullptr;
    }
    if (steps_object != nullptr) {
        if (PyLong_CheckExact(steps_object) == 0) {
            PyErr_SetString(PyExc_TypeError,
                            "window steps must be an exact integer");
            return nullptr;
        }
        steps = PyLong_AsLong(steps_object);
        if (PyErr_Occurred() != nullptr) {
            return nullptr;
        }
    }
    const Geometry<long> geometry{radix, multiplier, width, steps};
    if (!geometry.admitted()) {
        PyErr_SetString(PyExc_ValueError, "invalid open H window geometry");
        return nullptr;
    }
    if constexpr (std::endian::native != std::endian::little) {
        Py_RETURN_NONE;
    }
    number_compiler::native::certified_pi::Word word{};
    const Py_ssize_t transferred =
        number_compiler::native::read_unsigned_limbs(encoded, word);
    if (transferred < 0) {
        return nullptr;
    }
    if (static_cast<std::size_t>(transferred) > sizeof(word)) {
        Py_RETURN_NONE;
    }
    return emit(word, geometry, 0, nullptr, compact_object == Py_True,
                periodic);
}
inline PyObject *call(PyObject * /*unused*/, PyObject *args) {
    return call_impl(args, false);
}
inline PyObject *call_periodic(PyObject * /*unused*/, PyObject *args) {
    return call_impl(args, true);
}
} // namespace checked_radix_window_binding
#endif
