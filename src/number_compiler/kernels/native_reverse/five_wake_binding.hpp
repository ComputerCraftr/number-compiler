#ifndef NUMBER_COMPILER_FIVE_WAKE_BINDING_HPP
#define NUMBER_COMPILER_FIVE_WAKE_BINDING_HPP

#include <Python.h>
#include <cstddef>

namespace five_wake_binding {
inline PyObject *call(PyObject * /*unused*/, PyObject *args) {
    const char *source = nullptr, *edge = nullptr, *phase = nullptr,
               *wake = nullptr;
    Py_ssize_t size = 0, edge_size = 0, phase_size = 0, wake_size = 0;
    int pairs = 0, start = 0, count = 0;
    if (PyArg_ParseTuple(args, "s#y#y#y#iii:five_wake_query", &source, &size,
                         &edge, &edge_size, &phase, &phase_size, &wake,
                         &wake_size, &pairs, &start, &count) == 0) {
        return nullptr;
    }
    if (size < 2 || size > 4096 || edge_size != 9 || edge_size >= size ||
        phase_size < 9 || phase_size > 16 || wake_size != 8 || pairs < 1 ||
        pairs > 2048 || start < 0 || count < 1 || count > size ||
        start > 4096 || source[0] < '1' || source[0] > '9') {
        PyErr_SetString(PyExc_ValueError, "invalid five wake geometry");
        return nullptr;
    }
    for (Py_ssize_t index = 0; index < phase_size; ++index) {
        if (static_cast<unsigned char>(phase[index]) > 9U) {
            PyErr_SetString(PyExc_ValueError, "invalid five wake phase");
            return nullptr;
        }
    }
    for (Py_ssize_t index = 0; index < wake_size; ++index) {
        if (static_cast<unsigned char>(wake[index]) > 9U) {
            PyErr_SetString(PyExc_ValueError, "invalid five wake word");
            return nullptr;
        }
    }
    PyObject *packed = PyBytes_FromStringAndSize(nullptr, size);
    if (packed == nullptr) {
        return nullptr;
    }
    char *digits = PyBytes_AS_STRING(packed);
    Py_ssize_t mover = edge_size;
    bool scanning = true;
    for (Py_ssize_t index = 0; index < size; ++index) {
        const char decimal = source[size - 1 - index];
        if (decimal < '0' || decimal > '9') {
            Py_DECREF(packed);
            PyErr_SetString(PyExc_ValueError, "invalid five wake source");
            return nullptr;
        }
        const char digit = static_cast<char>(decimal - '0');
        digits[index] = digit;
        if (index < edge_size && digit != edge[index]) {
            Py_DECREF(packed);
            PyErr_SetString(PyExc_ValueError, "invalid five wake source");
            return nullptr;
        }
        if (index >= edge_size && index < size - 1 && scanning) {
            if (digit == 3) {
                ++mover;
            } else {
                scanning = false;
            }
        }
    }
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
    return Py_BuildValue("NnNn", packed, mover, result, size);
}
} // namespace five_wake_binding

#endif
