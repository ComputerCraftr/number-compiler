#ifndef NUMBER_COMPILER_PYTHON_UNSIGNED_LIMBS_HPP
#define NUMBER_COMPILER_PYTHON_UNSIGNED_LIMBS_HPP

#include "unsigned_limbs.hpp"
#include <Python.h>
#include <cstddef>
#include <patchlevel.h>

#if PY_VERSION_HEX >= 0x030D0000
namespace number_compiler::native {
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
} // namespace number_compiler::native
#endif

#endif
