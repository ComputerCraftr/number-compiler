#ifndef NUMBER_COMPILER_FIVE_WAKE_BINDING_HPP
#define NUMBER_COMPILER_FIVE_WAKE_BINDING_HPP

#include <Python.h>
#include <cstddef>

namespace five_wake_binding {
constexpr Py_ssize_t kMaximumSize = 4096;
constexpr Py_ssize_t kEdgeSize = 9;
constexpr Py_ssize_t kMaximumPhase = 16;
constexpr Py_ssize_t kWakeSize = 8;
constexpr int kMaximumPairs = 2048;
constexpr unsigned char kMaximumDigit = 9U;
struct WakeInput {
    const char *source = nullptr;
    const char *edge = nullptr;
    const char *phase = nullptr;
    const char *wake = nullptr;
    Py_ssize_t size = 0;
    Py_ssize_t edge_size = 0;
    Py_ssize_t phase_size = 0;
    Py_ssize_t wake_size = 0;
    int pairs = 0;
    int start = 0;
    int count = 0;
};
inline bool parse_input(PyObject *args, WakeInput &input) {
    auto &[source, edge, phase, wake, size, edge_size, phase_size, wake_size,
           pairs, start, count] = input;
    if (PyArg_ParseTuple(args, "s#y#y#y#iii:five_wake_query", &source, &size,
                         &edge, &edge_size, &phase, &phase_size, &wake,
                         &wake_size, &pairs, &start, &count) == 0) {
        return false;
    }
    if (size < 2 || size > kMaximumSize || edge_size != kEdgeSize ||
        edge_size >= size || phase_size < kEdgeSize ||
        phase_size > kMaximumPhase || wake_size != kWakeSize || pairs < 1 ||
        pairs > kMaximumPairs || start < 0 || count < 1 || count > size ||
        start > kMaximumSize || source[0] < '1' || source[0] > '9') {
        PyErr_SetString(PyExc_ValueError, "invalid five wake geometry");
        return false;
    }
    for (Py_ssize_t index = 0; index < phase_size; ++index) {
        if (static_cast<unsigned char>(phase[index]) > kMaximumDigit) {
            PyErr_SetString(PyExc_ValueError, "invalid five wake phase");
            return false;
        }
    }
    for (Py_ssize_t index = 0; index < wake_size; ++index) {
        if (static_cast<unsigned char>(wake[index]) > kMaximumDigit) {
            PyErr_SetString(PyExc_ValueError, "invalid five wake word");
            return false;
        }
    }
    return true;
}
inline bool decode_source(const WakeInput &input, PyObject *packed,
                          Py_ssize_t &mover) {
    const auto *source = input.source;
    const auto *edge = input.edge;
    const auto size = input.size;
    const auto edge_size = input.edge_size;
    char *digits = PyBytes_AS_STRING(packed);
    mover = edge_size;
    bool scanning = true;
    for (Py_ssize_t index = 0; index < size; ++index) {
        const char decimal = source[size - 1 - index];
        if (decimal < '0' || decimal > '9') {
            Py_DECREF(packed);
            PyErr_SetString(PyExc_ValueError, "invalid five wake source");
            return false;
        }
        const char digit = static_cast<char>(decimal - '0');
        digits[index] = digit;
        if (index < edge_size && digit != edge[index]) {
            Py_DECREF(packed);
            PyErr_SetString(PyExc_ValueError, "invalid five wake source");
            return false;
        }
        if (index >= edge_size && index < size - 1 && scanning) {
            if (digit == 3) {
                ++mover;
            } else {
                scanning = false;
            }
        }
    }
    return true;
}
inline PyObject *make_result(const WakeInput &input, PyObject *packed,
                             Py_ssize_t mover) {
    const auto *phase = input.phase;
    const auto *wake = input.wake;
    const auto size = input.size;
    const auto edge_size = input.edge_size;
    const auto phase_size = input.phase_size;
    const auto wake_size = input.wake_size;
    const auto pairs = input.pairs;
    const auto start = input.start;
    const auto count = input.count;
    const Py_ssize_t cycles = pairs / 6;
    const Py_ssize_t wake_length = cycles * wake_size;
    const Py_ssize_t total = phase_size + wake_length + 1;
    PyObject *result = Py_None;
    Py_INCREF(result);
    if (mover - edge_size >= (2 * pairs) + 1 && size - 1 - mover < 4 &&
        start <= total && count <= total - start) {
        Py_DECREF(result);
        result = PyTuple_New(count);
        if (result == nullptr) {
            Py_DECREF(packed);
            return nullptr;
        }
        for (int index = 0; index < count; ++index) {
            const Py_ssize_t pos = static_cast<Py_ssize_t>(start) + index;
            unsigned char digit = 3;
            if (pos < phase_size) {
                digit = static_cast<unsigned char>(phase[pos]);
            } else if (pos < phase_size + wake_length) {
                digit = static_cast<unsigned char>(
                    wake[(pos - phase_size) % wake_size]);
            }
            PyObject *item = PyLong_FromLong(static_cast<long>(digit));
            if (item == nullptr) {
                Py_DECREF(result);
                Py_DECREF(packed);
                return nullptr;
            }
            PyTuple_SET_ITEM(result, index, item);
        }
    }
    return result;
}
inline PyObject *call(PyObject * /*unused*/, PyObject *args) {
    WakeInput input;
    if (!parse_input(args, input)) {
        return nullptr;
    }
    PyObject *packed = PyBytes_FromStringAndSize(nullptr, input.size);
    if (packed == nullptr) {
        return nullptr;
    }
    Py_ssize_t mover = 0;
    if (!decode_source(input, packed, mover)) {
        return nullptr;
    }
    PyObject *result = make_result(input, packed, mover);
    if (result == nullptr) {
        return nullptr;
    }
    return Py_BuildValue("NnNn", packed, mover, result, input.size);
}

} // namespace five_wake_binding

#endif
