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
    if (PyArg_ParseTuple(args, "y#y#y#y#iii:five_wake_query", &source, &size,
                         &edge, &edge_size, &phase, &phase_size, &wake,
                         &wake_size, &pairs, &start, &count) == 0) {
        return nullptr;
    }
    if (size < 2 || size > 4096 || edge_size != 9 || edge_size >= size ||
        phase_size < 9 || phase_size > 16 || wake_size != 8 || pairs < 1 ||
        pairs > 2048 || start < 0 || count < 1 || count > size ||
        start > 4096 || source[size - 1] == 0) {
        PyErr_SetString(PyExc_ValueError, "invalid five wake geometry");
        return nullptr;
    }
    Py_ssize_t mover = edge_size;
    bool scanning = true;
    for (Py_ssize_t index = 0; index < size; ++index) {
        if (static_cast<unsigned char>(source[index]) > 9U ||
            (index < edge_size && source[index] != edge[index])) {
            PyErr_SetString(PyExc_ValueError, "invalid five wake source");
            return nullptr;
        }
        if (index >= edge_size && index < size - 1 && scanning) {
            if (source[index] == 3) {
                ++mover;
            } else {
                scanning = false;
            }
        }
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
    const Py_ssize_t cycles = pairs / 6;
    const Py_ssize_t wake_length = cycles * wake_size;
    const Py_ssize_t total = phase_size + wake_length + 1;
    PyObject *result = Py_None;
    Py_INCREF(result);
    if (mover - edge_size >= (2 * pairs) + 1 && start <= total &&
        count <= total - start) {
        Py_DECREF(result);
        result = PyBytes_FromStringAndSize(nullptr, count);
        if (result == nullptr) {
            return nullptr;
        }
        char *out = PyBytes_AS_STRING(result);
        for (int index = 0; index < count; ++index) {
            const Py_ssize_t pos = static_cast<Py_ssize_t>(start) + index;
            if (pos < phase_size) {
                out[index] = phase[pos];
            } else if (pos < phase_size + wake_length) {
                out[index] = wake[(pos - phase_size) % wake_size];
            } else {
                out[index] = 3;
            }
        }
    }
    return Py_BuildValue("nNn", mover, result, size);
}
} // namespace five_wake_binding

#endif
