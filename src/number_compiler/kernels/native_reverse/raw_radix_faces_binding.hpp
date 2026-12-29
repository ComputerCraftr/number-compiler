#ifndef NUMBER_COMPILER_RAW_RADIX_FACES_BINDING_HPP
#define NUMBER_COMPILER_RAW_RADIX_FACES_BINDING_HPP

#include "raw_radix_faces.hpp"
#include <Python.h>
#include <cstddef>
#include <exception>
#include <new>
#include <string_view>

namespace raw_radix_faces_binding {
inline PyObject *call(PyObject * /*unused*/, PyObject *args) {
    const char *data = nullptr;
    const char *support = nullptr;
    Py_ssize_t size = 0;
    Py_ssize_t support_size = 0;
    int multiplier = 0;
    int t0 = 0;
    int s0 = 0;
    int n0 = 0;
    int u0 = 0;
    int t1 = 0;
    int s1 = 0;
    int n1 = 0;
    int u1 = 0;
    unsigned long long cap = 0;
    if (PyArg_ParseTuple(args, "y#y#iiiiiiiiiK", &data, &size, &support,
                         &support_size, &multiplier, &t0, &s0, &n0, &u0, &t1,
                         &s1, &n1, &u1, &cap) == 0) {
        return nullptr;
    }
    try {
        const auto result = reflected_multiply::raw_faces::issue(
            std::string_view(data, static_cast<std::size_t>(size)), multiplier,
            {{{t0, s0, n0, u0}, {t1, s1, n1, u1}}}, cap,
            std::string_view(support, static_cast<std::size_t>(support_size)));
        if (PyErr_CheckSignals() < 0) {
            return nullptr;
        }
        return Py_BuildValue(
            "(y#y#iiO(KKKKKK))", result.digits[0].data(),
            static_cast<Py_ssize_t>(result.digits[0].size()),
            result.digits[1].data(),
            static_cast<Py_ssize_t>(result.digits[1].size()), result.units[0],
            result.units[1], result.refused ? Py_True : Py_False,
            static_cast<unsigned long long>(result.work),
            static_cast<unsigned long long>(result.tiles),
            static_cast<unsigned long long>(result.fringe),
            static_cast<unsigned long long>(result.represented),
            static_cast<unsigned long long>(result.visits),
            static_cast<unsigned long long>(result.live_bytes));
    } catch (const std::bad_alloc &) {
        return PyErr_NoMemory();
    } catch (const std::exception &error) {
        PyErr_SetString(PyExc_ValueError, error.what());
        return nullptr;
    }
}

} // namespace raw_radix_faces_binding

#endif
