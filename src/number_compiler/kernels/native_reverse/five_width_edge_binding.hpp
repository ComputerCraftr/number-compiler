#ifndef NUMBER_COMPILER_FIVE_WIDTH_EDGE_BINDING_HPP
#define NUMBER_COMPILER_FIVE_WIDTH_EDGE_BINDING_HPP

#include "decimal_edges.hpp"
#include <Python.h>
#include <algorithm>
#include <array>
#include <cstddef>
#include <new>
#include <string>
#include <string_view>

namespace five_width_edge_binding {
// This bounded packet preserves chronological face observations.  The
// receiver must authenticate the source and the physical clock separately.
inline PyObject *call(PyObject * /*unused*/, PyObject *args) {
    const char *high_data = nullptr, *low_data = nullptr;
    Py_ssize_t high_size = 0, low_size = 0;
    int width = 0, max_width = 0, ticks = 12;
    if (PyArg_ParseTuple(args, "y#y#ii|i", &high_data, &high_size, &low_data,
                         &low_size, &width, &max_width, &ticks) == 0) {
        return nullptr;
    }
    if ((ticks != 12 && ticks != 24) || high_size < 3 + (2 * ticks) ||
        high_size != low_size || width < 2 || high_size > width / 2 ||
        width > 262144 || max_width < width || max_width > 262144) {
        PyErr_SetString(PyExc_ValueError, "invalid five-width edge geometry");
        return nullptr;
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
        PyErr_SetString(PyExc_ValueError, "invalid five-width edge digits");
        return nullptr;
    }
    try {
        decimal_edges::State current{
            std::string(high),
            std::string(low),
            static_cast<std::size_t>(width),
        };
        decimal_edges::State next{};
        std::array<std::array<int, 25>, 24> rows{};
        std::size_t completed = 0, examined = 0;
        int attempted = 0;
        const char *refusal = "none";
        for (int tick = 0; tick < ticks; ++tick) {
            auto &row = rows[static_cast<std::size_t>(tick)];
            ++attempted;
            const auto zeros = current.low.find_first_not_of('\0');
            examined +=
                zeros == std::string::npos ? current.low.size() : zeros + 1;
            if (zeros == std::string::npos || zeros + 1 >= current.low.size()) {
                refusal = "halo";
                break;
            }
            const auto extent = current.low.size() - zeros - 1;
            const int inlet = static_cast<unsigned char>(current.low[zeros]);
            const int adjacent =
                static_cast<unsigned char>(current.low[zeros + 1]);
            const int birth = inlet / 2;
            const auto next_width =
                current.width - zeros + (birth != 0 ? 1 : 0);
            if (next_width > static_cast<std::size_t>(max_width)) {
                refusal = "width";
                break;
            }
            if (extent < 5) {
                refusal = "halo";
                break;
            }
            const int following =
                static_cast<unsigned char>(current.low[zeros + 2]);
            if (extent > next_width / 2) {
                refusal = "overlap";
                break;
            }
            const auto leading = current.leading();
            const int head = static_cast<unsigned char>(leading[0]),
                      head_next = static_cast<unsigned char>(leading[1]);
            const int high_tail =
                static_cast<unsigned char>(leading[extent - 1]);
            const int low_tail = static_cast<unsigned char>(
                current.low[zeros + extent - (birth != 0 ? 1 : 0)]);
            const int high_previous =
                static_cast<unsigned char>(leading[extent - 2]);
            const int low_previous = static_cast<unsigned char>(
                current.low[zeros + extent - 1 - (birth != 0 ? 1 : 0)]);
            const auto old_width = current.width;
            next.cells = current.cells;
            examined += zeros + 1; // reflected_step repeats the zero scan.
            if (!decimal_edges::reflected_step(
                    current, next, 5, static_cast<std::size_t>(max_width))) {
                PyErr_SetString(PyExc_ArithmeticError,
                                "five-width edge preflight disagreed");
                return nullptr;
            }
            row = {
                static_cast<int>(old_width),
                static_cast<int>(next.width),
                static_cast<int>(zeros),
                inlet,
                adjacent,
                head,
                head_next,
                birth,
                head / 2,
                following,
                static_cast<int>(next.leading()[0]),
                static_cast<int>(next.leading()[1]),
                static_cast<int>(next.low[0]),
                static_cast<int>(next.low[1]),
                high_tail,
                high_tail / 2,
                low_tail,
                low_tail / 2,
                static_cast<int>(next.low[2]),
                static_cast<int>(next.low[3]),
                static_cast<int>(next.low[4]),
                high_previous,
                low_previous,
                static_cast<int>(next.leading().back()),
                static_cast<int>(next.low.back()),
            };
            std::swap(current, next);
            ++completed;
        }
        if (PyErr_CheckSignals() < 0) {
            return nullptr;
        }
        PyObject *records = PyTuple_New(static_cast<Py_ssize_t>(completed));
        if (records == nullptr) {
            return nullptr;
        }
        for (std::size_t index = 0; index < completed; ++index) {
            const auto &record = rows[index];
            PyObject *item = Py_BuildValue(
                "(iiiiiiiiiiiiiiiiiiiiiiiii)", record[0], record[1], record[2],
                record[3], record[4], record[5], record[6], record[7],
                record[8], record[9], record[10], record[11], record[12],
                record[13], record[14], record[15], record[16], record[17],
                record[18], record[19], record[20], record[21], record[22],
                record[23], record[24]);
            if (item == nullptr) {
                Py_DECREF(records);
                return nullptr;
            }
            PyTuple_SET_ITEM(records, static_cast<Py_ssize_t>(index), item);
        }
        return Py_BuildValue(
            "(y#y#iKKiNs)", current.high.c_str() + current.high_offset,
            static_cast<Py_ssize_t>(current.low.size()), current.low.c_str(),
            static_cast<Py_ssize_t>(current.low.size()),
            static_cast<int>(current.width),
            static_cast<unsigned long long>(current.cells),
            static_cast<unsigned long long>(examined), attempted, records,
            refusal);
    } catch (const std::bad_alloc &) {
        return PyErr_NoMemory();
    }
}

} // namespace five_width_edge_binding

#endif
