#ifndef NUMBER_COMPILER_PYTHON_UNSIGNED_LIMBS_HPP
#define NUMBER_COMPILER_PYTHON_UNSIGNED_LIMBS_HPP

#include "unsigned_limbs.hpp"
#include <Python.h>
#include <cstddef>
#include <cstring>

namespace number_compiler::native {
#if PY_VERSION_HEX >= 0x030D0000
template <std::size_t N>
inline Py_ssize_t read_unsigned_limbs(PyObject *value, Limbs<N> &limbs) {
    constexpr int flags = Py_ASNATIVEBYTES_LITTLE_ENDIAN |
                          Py_ASNATIVEBYTES_UNSIGNED_BUFFER |
                          Py_ASNATIVEBYTES_REJECT_NEGATIVE;
    return PyLong_AsNativeBytes(value, limbs.data(), sizeof(limbs), flags);
}

template <std::size_t N>
inline PyObject *write_unsigned_limbs(const Limbs<N> &limbs) {
    return PyLong_FromUnsignedNativeBytes(limbs.data(), sizeof(limbs),
                                          Py_ASNATIVEBYTES_LITTLE_ENDIAN);
}
#else
// CPython 3.11 and 3.12 expose these operations on int. Only exact
// integers can enter, and both transfers have a fixed scratch width.
template <std::size_t N>
inline Py_ssize_t read_unsigned_limbs(PyObject *value, Limbs<N> &limbs) {
    if (!PyLong_CheckExact(value)) {
        PyErr_SetString(PyExc_TypeError, "exact integer required");
        return -1;
    }
    constexpr Py_ssize_t size = sizeof(limbs);
    PyObject *bytes =
        PyObject_CallMethod(value, "to_bytes", "ns", size, "little");
    if (bytes == nullptr) {
        return -1;
    }
    std::memcpy(limbs.data(), PyBytes_AS_STRING(bytes), size);
    Py_DECREF(bytes);
    return size;
}

template <std::size_t N>
inline PyObject *write_unsigned_limbs(const Limbs<N> &limbs) {
    return PyObject_CallMethod(
        reinterpret_cast<PyObject *>(&PyLong_Type), "from_bytes", "y#s",
        reinterpret_cast<const char *>(limbs.data()),
        static_cast<Py_ssize_t>(sizeof(limbs)), "little");
}
#endif
} // namespace number_compiler::native

#endif
