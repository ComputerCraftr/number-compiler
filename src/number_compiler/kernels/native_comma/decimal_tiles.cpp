#include "../native_common/module_init.h"
#include <Python.h>

#include <algorithm>
#include <cstdint>
#include <cstring>
#include <numeric>

#ifdef __SSE2__
#include <emmintrin.h>
#elif defined(__ARM_NEON)
#include <arm_neon.h>
#endif

namespace {
std::uint64_t pack_digits(const std::uint8_t *digits) {
#ifdef __SSE2__
    // Each 16-bit lane holds two decimal bytes. Pack the second nibble into
    // the first byte, then compact the eight 16-bit lanes to one 64-bit word.
    const __m128i input =
        _mm_loadu_si128(reinterpret_cast<const __m128i_u *>(digits));
    const __m128i low = _mm_and_si128(input, _mm_set1_epi16(0x000f));
    const __m128i high =
        _mm_and_si128(_mm_srli_epi16(input, 4), _mm_set1_epi16(0x00f0));
    const __m128i pairs = _mm_or_si128(low, high);
    const __m128i compact = _mm_packus_epi16(pairs, _mm_setzero_si128());
    return static_cast<std::uint64_t>(_mm_cvtsi128_si64(compact));
#elif defined(__ARM_NEON)
    const uint8x16_t input = vld1q_u8(digits);
    const uint16x8_t lanes = vreinterpretq_u16_u8(input);
    const uint16x8_t low = vandq_u16(lanes, vdupq_n_u16(0x000f));
    const uint16x8_t high =
        vandq_u16(vshrq_n_u16(lanes, 4), vdupq_n_u16(0x00f0));
    const uint8x8_t compact = vmovn_u16(vorrq_u16(low, high));
    return vget_lane_u64(vreinterpret_u64_u8(compact), 0);
#else
    std::uint64_t packed = 0;
    for (unsigned index = 0; index < 16; ++index) {
        packed |= std::uint64_t(digits[index]) << (4 * index);
    }
    return packed;
#endif
}

PyObject *pack_collar([[maybe_unused]] PyObject *module, PyObject *args) {
    const char *low = nullptr, *high = nullptr;
    Py_ssize_t low_size = 0, high_size = 0;
    Py_ssize_t run = 0, width = 0, start = 0;
    int fill = 0;
    if (PyArg_ParseTuple(args, "y#iny#nn:pack_collar", &low, &low_size, &fill,
                         &run, &high, &high_size, &width, &start) == 0) {
        return nullptr;
    }
    if ((fill != 0 && fill != 9) || run < 0 || width < 1 || start < 0 ||
        low_size > PY_SSIZE_T_MAX - run ||
        high_size > PY_SSIZE_T_MAX - low_size - run ||
        (width > low_size + run + high_size &&
         (width != 1 || low_size != 0 || run != 0 || high_size != 0))) {
        PyErr_SetString(PyExc_ValueError, "invalid decimal collar");
        return nullptr;
    }
    for (Py_ssize_t index = 0; index < low_size; ++index) {
        if (static_cast<unsigned char>(low[index]) > 9) {
            PyErr_SetString(PyExc_ValueError, "invalid low decimal digit");
            return nullptr;
        }
    }
    for (Py_ssize_t index = 0; index < high_size; ++index) {
        if (static_cast<unsigned char>(high[index]) > 9) {
            PyErr_SetString(PyExc_ValueError, "invalid high decimal digit");
            return nullptr;
        }
    }
    // The canonical all-zero collar has logical width one with no stored
    // edge or run. Its only digit is implicit, so no source byte exists.
    if (low_size == 0 && run == 0 && high_size == 0) {
        return PyLong_FromLong(0);
    }
    alignas(16) std::uint8_t digits[16] = {};
    if (start < width) {
        const Py_ssize_t available = std::min<Py_ssize_t>(16, width - start);
        const Py_ssize_t run_start = low_size;
        const Py_ssize_t high_start = low_size + run;
        const Py_ssize_t end = start + available;
        const Py_ssize_t low_end = std::min(end, low_size);
        if (start < low_end) {
            std::memcpy(digits, low + start,
                        static_cast<std::size_t>(low_end - start));
        }
        const Py_ssize_t fill_start = std::max(start, run_start);
        const Py_ssize_t fill_end = std::min(end, high_start);
        if (fill_start < fill_end) {
            std::memset(digits + (fill_start - start), fill,
                        static_cast<std::size_t>(fill_end - fill_start));
        }
        const Py_ssize_t copy_start = std::max(start, high_start);
        if (copy_start < end) {
            std::memcpy(digits + (copy_start - start),
                        high + (copy_start - high_start),
                        static_cast<std::size_t>(end - copy_start));
        }
    }
    return PyLong_FromUnsignedLongLong(pack_digits(digits));
}

PyObject *pack_value([[maybe_unused]] PyObject *module, PyObject *args) {
    PyObject *number = nullptr;
    int count = 0;
    if (PyArg_ParseTuple(args, "Oi:pack_value", &number, &count) == 0) {
        return nullptr;
    }
    if (!PyLong_CheckExact(number)) {
        PyErr_SetString(PyExc_TypeError,
                        "decimal tile requires an exact integer");
        return nullptr;
    }
    unsigned long long value = PyLong_AsUnsignedLongLong(number);
    if (PyErr_Occurred() != nullptr) {
        return nullptr;
    }
    if (count < 0 || count > 16 || value >= 10000000000000000ULL) {
        PyErr_SetString(PyExc_ValueError, "decimal tile width must be 0..16");
        return nullptr;
    }
    alignas(16) std::uint8_t digits[16] = {};
    for (int index = 0; index < count; ++index) {
        digits[index] = static_cast<std::uint8_t>(value % 10);
        value /= 10;
    }
    if (value != 0) {
        PyErr_SetString(PyExc_ValueError,
                        "decimal tile value exceeds its width");
        return nullptr;
    }
    return PyLong_FromUnsignedLongLong(pack_digits(digits));
}

PyObject *unpack_word([[maybe_unused]] PyObject *module, PyObject *args) {
    PyObject *number = nullptr;
    if (PyArg_ParseTuple(args, "O:unpack_word", &number) == 0) {
        return nullptr;
    }
    if (!PyLong_CheckExact(number)) {
        PyErr_SetString(PyExc_TypeError,
                        "packed tile requires an exact integer");
        return nullptr;
    }
    std::uint64_t value = PyLong_AsUnsignedLongLong(number);
    if (PyErr_Occurred() != nullptr) {
        return nullptr;
    }
    PyObject *result = PyTuple_New(16);
    if (result == nullptr) {
        return nullptr;
    }
    for (int index = 0; index < 16; ++index) {
        const unsigned digit = value & 15U;
        if (digit > 9) {
            Py_DECREF(result);
            PyErr_SetString(PyExc_ValueError, "invalid packed decimal digit");
            return nullptr;
        }
        PyObject *item = PyLong_FromLong(digit);
        if (item == nullptr) {
            Py_DECREF(result);
            return nullptr;
        }
        PyTuple_SET_ITEM(result, index, item);
        value >>= 4U;
    }
    return result;
}

PyObject *render_word([[maybe_unused]] PyObject *module, PyObject *args) {
    PyObject *number = nullptr;
    int count = 0;
    if (PyArg_ParseTuple(args, "Oi:render_word", &number, &count) == 0) {
        return nullptr;
    }
    if (!PyLong_CheckExact(number)) {
        PyErr_SetString(PyExc_TypeError,
                        "packed tile requires an exact integer");
        return nullptr;
    }
    std::uint64_t value = PyLong_AsUnsignedLongLong(number);
    if (PyErr_Occurred() != nullptr) {
        return nullptr;
    }
    if (count < 1 || count > 16) {
        PyErr_SetString(PyExc_ValueError, "decimal tile width must be 1..16");
        return nullptr;
    }
    char output[16];
    for (int index = 0; index < count; ++index) {
        const unsigned digit = value & 15U;
        if (digit > 9) {
            PyErr_SetString(PyExc_ValueError, "invalid packed decimal digit");
            return nullptr;
        }
        output[count - index - 1] = static_cast<char>('0' + digit);
        value >>= 4U;
    }
    return PyBytes_FromStringAndSize(output, count);
}

// Bounded local geometry only.  The source owner must authenticate its
// chart, clock residue and receiving action before this result is consumed.
int positive_mod(int value, int modulus) {
    const int residue = value % modulus;
    return residue < 0 ? residue + modulus : residue;
}

int floor_div(int value, int divisor) {
    const int quotient = value / divisor;
    return value < 0 && value % divisor != 0 ? quotient - 1 : quotient;
}

PyObject *weighted_arc([[maybe_unused]] PyObject *module, PyObject *args) {
    PyObject *raw_f = nullptr, *raw_x = nullptr, *raw_r = nullptr,
             *raw_entry = nullptr;
    if (PyArg_ParseTuple(args, "OOOO:weighted_arc", &raw_f, &raw_x, &raw_r,
                         &raw_entry) == 0) {
        return nullptr;
    }
    if (!PyLong_CheckExact(raw_f) || !PyLong_CheckExact(raw_x) ||
        !PyLong_CheckExact(raw_r) || !PyLong_CheckExact(raw_entry)) {
        PyErr_SetString(PyExc_TypeError,
                        "weighted arc requires exact integer coordinates");
        return nullptr;
    }
    const long f_long = PyLong_AsLong(raw_f), x_long = PyLong_AsLong(raw_x);
    const long r_long = PyLong_AsLong(raw_r),
               entry_long = PyLong_AsLong(raw_entry);
    if (PyErr_Occurred() != nullptr) {
        return nullptr;
    }
    if (f_long < 1 || f_long > 9 || entry_long < 0 || entry_long > 1 ||
        x_long < ((entry_long != 0) ? 0 : 1) ||
        x_long > ((entry_long != 0) ? 89 + f_long : 540) || r_long < 0 ||
        r_long > 540) {
        PyErr_SetString(PyExc_ValueError,
                        "weighted arc chart is outside its admitted envelope");
        return nullptr;
    }
    const int leading_digit = static_cast<int>(f_long),
              magnitude = static_cast<int>(x_long);
    const int residue = static_cast<int>(r_long),
              entry = static_cast<int>(entry_long);
    const int signed_offset = (entry != 0) ? magnitude : -magnitude;
    const int divisor = std::gcd(leading_digit, 10),
              anchor = positive_mod(signed_offset, divisor);
    const int period = 10 / divisor;
    int prefix[10] = {}, digits[10] = {}, entering = -1, displacement = 0;
    for (int index = 0; index < period; ++index) {
        digits[index] = (anchor + (index * leading_digit)) % 10;
        if (digits[index] == positive_mod(signed_offset, 10)) {
            entering = index;
        }
        prefix[index] = displacement;
        displacement += (10 * digits[index]) + leading_digit;
    }
    if (entering < 0 || displacement % period != 0 || residue < 0 ||
        residue >= displacement || ((entry == 0) && residue != 0)) {
        PyErr_SetString(PyExc_ValueError,
                        "weighted arc residue does not match its orbit");
        return nullptr;
    }
    const int multiplier = displacement / period;
    int seam = 0, tick = 0, headroom = magnitude,
        constant_numerator = multiplier;
    const int immediate = static_cast<int>(
        (entry == 0) && magnitude <= (leading_digit < 9 ? 1 : 0));
    if (immediate == 0) {
        seam = positive_mod(signed_offset - residue - prefix[entering],
                            displacement);
        // Prefixes increase strictly and stay below displacement. Since the
        // seam is also below displacement, the old quotient is only zero or
        // one. The earliest crossing, if any, wins over every zero quotient.
        int first = 0;
        const int threshold = displacement - seam - (leading_digit < 9 ? 1 : 0);
        for (int index = 0; index < period; ++index) {
            if (prefix[index] >= threshold) {
                first = index - period;
                break;
            }
        }
        tick = first - 1;
        const int period_quotient = floor_div(tick, period),
                  index = tick - (period_quotient * period);
        headroom = -(seam + (period_quotient * displacement) + prefix[index]);
        const int difference =
            signed_offset - residue - seam - prefix[entering];
        if (difference % displacement != 0) {
            PyErr_SetString(PyExc_ArithmeticError,
                            "weighted arc transport does not close");
            return nullptr;
        }
        const int start = ((difference / displacement) * period) + entering;
        constant_numerator = ((tick - start + 1) * multiplier) - residue;
        if ((entry == 0) && constant_numerator <= 0) {
            PyErr_SetString(PyExc_ArithmeticError,
                            "weighted arc has nonpositive Near duration");
            return nullptr;
        }
    }
    if (headroom < 1 || headroom > 540) {
        PyErr_SetString(PyExc_ArithmeticError,
                        "weighted arc has invalid seam headroom");
        return nullptr;
    }
    const int digit = positive_mod(-headroom, 10);
    const int low = (10 * digit) + leading_digit;
    int increment = 0, fork = -1;
    if (leading_digit < 9) {
        if (headroom > low + 1) {
            increment = low;
        } else if (headroom == low + 1) {
            fork = leading_digit + 1;
        } else {
            increment = low + 1;
        }
    } else if (headroom > low) {
        increment = low;
    } else if (headroom <= (10 * digit) + 1) {
        increment = (10 * digit) + 1;
    } else {
        fork = 0;
    }
    int next_f = 0, next_x = 0, advance = 0;
    if (fork < 0) {
        next_f = (leading_digit % 9) + 1;
        next_x = increment - headroom;
        advance = static_cast<int>(leading_digit == 9);
        if (next_x < 0 || next_x > 89 + next_f) {
            PyErr_SetString(PyExc_ArithmeticError,
                            "weighted arc has invalid receiving chart");
            return nullptr;
        }
    }
    // anchor, seam, period, displacement, tick, headroom, receiving sector,
    // receiving coordinate, fork (-1 means crossing), exponent advance,
    // affine scale numerator, affine constant numerator, common denominator,
    // and an immediate-Near marker (whose seam coordinate is not issued).
    return Py_BuildValue("(iiiiiiiiiiiiii)", anchor, seam, period, displacement,
                         tick, headroom, next_f, next_x, fork, advance, entry,
                         constant_numerator, multiplier, immediate);
}

PyObject *backend([[maybe_unused]] PyObject *module,
                  [[maybe_unused]] PyObject *args) {
#ifdef __SSE2__
    return PyUnicode_FromString("sse2");
#elif defined(__ARM_NEON)
    return PyUnicode_FromString("neon");
#else
    return PyUnicode_FromString("portable");
#endif
}

PyMethodDef methods[] = {
    {"backend", backend, METH_NOARGS, "Identify the compiled packing kernel."},
    {
        "weighted_arc",
        weighted_arc,
        METH_VARARGS,
        "Evaluate bounded local weighted arc arithmetic; caller authenticates "
        "the "
        "source.",
    },
    {"pack_collar", pack_collar, METH_VARARGS, "Pack a guarded collar cut."},
    {"render_word", render_word, METH_VARARGS, "Render a packed decimal word."},
    {
        "unpack_word",
        unpack_word,
        METH_VARARGS,
        "Receive a packed decimal tile.",
    },
    {"pack_value", pack_value, METH_VARARGS, "Pack a bounded decimal word."},
    {nullptr, nullptr, 0, nullptr},
};

PyModuleDef module = {
    PyModuleDef_HEAD_INIT,
    "_comma_decimal",
    nullptr,
    -1,
    methods,
    nullptr,
    nullptr,
    nullptr,
    nullptr,
};
} // namespace

extern "C" PyObject *number_compiler_comma_decimal_module_create() {
    return PyModule_Create(&module);
}
