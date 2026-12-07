#include "../native_common/bitplane_word.hpp"
#include <Python.h>

#include <cstdint>

namespace {
constexpr std::uint64_t repeater(unsigned period) {
    std::uint64_t result = 0;
    for (unsigned offset = 0; offset < 64; offset += period) {
        result |= std::uint64_t{1} << offset;
    }
    return result;
}

bool exact_unsigned(PyObject *value, std::uint64_t &result) {
    if (!PyLong_CheckExact(value)) {
        PyErr_SetString(PyExc_TypeError,
                        "periodic tile coordinates must be exact integers");
        return false;
    }
    result = PyLong_AsUnsignedLongLong(value);
    return PyErr_Occurred() == nullptr;
}

PyObject *pack_periodic_segments(PyObject *, PyObject *args) {
    PyObject *period_value = nullptr;
    PyObject *segments = nullptr;
    if (!PyArg_ParseTuple(args, "OO:pack_periodic_segments", &period_value,
                          &segments)) {
        return nullptr;
    }
    std::uint64_t period = 0;
    if (!exact_unsigned(period_value, period)) {
        return nullptr;
    }
    if ((period != 7 && period != 21) || !PyTuple_CheckExact(segments) ||
        PyTuple_GET_SIZE(segments) < 1 || PyTuple_GET_SIZE(segments) > 3) {
        PyErr_SetString(
            PyExc_ValueError,
            "periodic tile requires 1..3 segments of period 7 or 21");
        return nullptr;
    }
    const auto motif_mask = bitplane_word::ones(static_cast<unsigned>(period));
    const auto copies = period == 7 ? repeater(7) : repeater(21);
    std::uint64_t packed = 0;
    unsigned width = 0;
    const auto size = PyTuple_GET_SIZE(segments);
    for (Py_ssize_t index = 0; index < size; ++index) {
        PyObject *const segment = PyTuple_GET_ITEM(segments, index);
        if (!PyTuple_CheckExact(segment) || PyTuple_GET_SIZE(segment) != 3) {
            PyErr_SetString(
                PyExc_ValueError,
                "periodic segment requires motif, phase and length");
            return nullptr;
        }
        std::uint64_t motif = 0, phase = 0, count = 0;
        if (!exact_unsigned(PyTuple_GET_ITEM(segment, 0), motif) ||
            !exact_unsigned(PyTuple_GET_ITEM(segment, 1), phase) ||
            !exact_unsigned(PyTuple_GET_ITEM(segment, 2), count)) {
            return nullptr;
        }
        if (motif > motif_mask || phase >= period || count < 1 ||
            count > 64 - width) {
            PyErr_SetString(
                PyExc_ValueError,
                "periodic tile exceeds its motif, phase or word width");
            return nullptr;
        }
        const auto rotated =
            ((motif >> phase) | (motif << (period - phase))) & motif_mask;
        // The repeated fields are disjoint. Unsigned multiplication packs the
        // entire periodic run in one word; overflow discards bits past its cut.
        const auto run = (rotated * copies) &
                         bitplane_word::ones(static_cast<unsigned>(count));
        packed |= run << width;
        width += static_cast<unsigned>(count);
    }
    return PyLong_FromUnsignedLongLong(packed);
}

PyMethodDef methods[] = {
    {"pack_periodic_segments", pack_periodic_segments, METH_VARARGS,
     "Pack bounded ordered binary motif segments, with least significant bit "
     "first."},
    {nullptr, nullptr, 0, nullptr},
};

PyModuleDef module = {PyModuleDef_HEAD_INIT,
                      "_power_quotient_tile",
                      nullptr,
                      -1,
                      methods,
                      nullptr,
                      nullptr,
                      nullptr,
                      nullptr};
} // namespace

PyMODINIT_FUNC PyInit__power_quotient_tile();

PyMODINIT_FUNC PyInit__power_quotient_tile() {
    return PyModule_Create(&module);
}
