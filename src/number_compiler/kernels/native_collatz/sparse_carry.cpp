#include <Python.h>

#include <cstdint>
#include <limits>

// CPython derives this symbol from the extension module name.
// NOLINTNEXTLINE(bugprone-reserved-identifier)
PyMODINIT_FUNC PyInit__collatz_carry();

namespace {
constexpr unsigned long long max_word =
    std::numeric_limits<std::uint32_t>::max();
constexpr unsigned long long max_phases = 4096;

bool word(PyObject *object, std::uint32_t &value) {
    if (!PyLong_CheckExact(object)) {
        PyErr_SetString(PyExc_TypeError,
                        "sparse carry operands must be exact integers");
        return false;
    }
    const auto converted = PyLong_AsUnsignedLongLong(object);
    if (PyErr_Occurred() != nullptr) {
        return false;
    }
    if (converted > max_word) {
        PyErr_SetString(PyExc_ValueError,
                        "sparse carry operand exceeds 32 bits");
        return false;
    }
    value = static_cast<std::uint32_t>(converted);
    return true;
}

PyObject *first_sparse_phase([[maybe_unused]] PyObject *module,
                             PyObject *args) {
    PyObject *source_arg = nullptr;
    PyObject *cuts_arg = nullptr;
    PyObject *step3_arg = nullptr;
    PyObject *step5_arg = nullptr;
    PyObject *limit_arg = nullptr;
    if (PyArg_UnpackTuple(args, "first_sparse_phase", 5, 5, &source_arg,
                          &cuts_arg, &step3_arg, &step5_arg, &limit_arg) == 0) {
        return nullptr;
    }
    std::uint32_t source = 0, cuts = 0, step3 = 0, step5 = 0, limit = 0;
    if (!word(source_arg, source) || !word(cuts_arg, cuts) ||
        !word(step3_arg, step3) || !word(step5_arg, step5) ||
        !word(limit_arg, limit)) {
        return nullptr;
    }
    if (((source & step3 & step5) & 1U) == 0 || cuts == 0 ||
        limit > max_phases) {
        PyErr_SetString(PyExc_ValueError,
                        "invalid bounded sparse carry request");
        return nullptr;
    }

    // The selected bits lie below 32. Unsigned wrap preserves this projection
    // even when the receiving ring is narrower than the machine word.
    const std::uint32_t step15 = step3 * step5;
    auto row3 = source;
    auto row5 = source;
    auto row15 = source;
    for (std::uint32_t phase = 1; phase <= limit; ++phase) {
        row3 *= step3;
        row5 *= step5;
        row15 *= step15;
        if ((((row3 ^ source) | (row5 ^ source) | (row15 ^ source)) & cuts) ==
            0) {
            return PyLong_FromUnsignedLong(phase);
        }
    }
    Py_RETURN_NONE;
}

PyMethodDef methods[] = {
    {"first_sparse_phase", first_sparse_phase, METH_VARARGS, nullptr},
    {nullptr, nullptr, 0, nullptr},
};

PyModuleDef module = {
    PyModuleDef_HEAD_INIT,
    "_collatz_carry",
    nullptr,
    -1,
    methods,
    nullptr,
    nullptr,
    nullptr,
    nullptr,
};
} // namespace

PyMODINIT_FUNC PyInit__collatz_carry() { return PyModule_Create(&module); }
