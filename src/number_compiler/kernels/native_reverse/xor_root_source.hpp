#ifndef NUMBER_COMPILER_NATIVE_REVERSE_XOR_ROOT_SOURCE_HPP
#define NUMBER_COMPILER_NATIVE_REVERSE_XOR_ROOT_SOURCE_HPP

#include "../native_common/certified_root.hpp"
#include <Python.h>

namespace xor_root_source {
using number_compiler::native::certified_root::Context;
using number_compiler::native::certified_root::refine;
using number_compiler::native::certified_root::small_sqrt;
struct Owned {
    PyObject *value;
    explicit Owned(PyObject *object) : value(object) {}
    ~Owned() { Py_XDECREF(value); }
    Owned(const Owned &) = delete;
    Owned &operator=(const Owned &) = delete;
};
} // namespace xor_root_source
#endif
