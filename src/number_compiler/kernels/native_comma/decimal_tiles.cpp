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
constexpr int max_decimal_digit = 9;
constexpr int decimal_radix = 10;
constexpr int tile_width = 16;
constexpr int entry_base_limit = 89;
constexpr int near_headroom_limit = 540;
constexpr unsigned long long tile_value_limit = 10000000000000000ULL;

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

PyObject *pack_collar(PyObject * /*module*/, PyObject *args) {
    const char *low = nullptr;
    const char *high = nullptr;
    Py_ssize_t low_size = 0;
    Py_ssize_t high_size = 0;
    Py_ssize_t run = 0;
    Py_ssize_t width = 0;
    Py_ssize_t start = 0;
    int fill = 0;
    if (PyArg_ParseTuple(args, "y#iny#nn:pack_collar", &low, &low_size, &fill,
                         &run, &high, &high_size, &width, &start) == 0) {
        return nullptr;
    }
    if ((fill != 0 && fill != max_decimal_digit) || run < 0 || width < 1 ||
        start < 0 || low_size > PY_SSIZE_T_MAX - run ||
        high_size > PY_SSIZE_T_MAX - low_size - run ||
        (width > low_size + run + high_size &&
         (width != 1 || low_size != 0 || run != 0 || high_size != 0))) {
        PyErr_SetString(PyExc_ValueError, "invalid decimal collar");
        return nullptr;
    }
    for (Py_ssize_t index = 0; index < low_size; ++index) {
        if (static_cast<unsigned char>(low[index]) > max_decimal_digit) {
            PyErr_SetString(PyExc_ValueError, "invalid low decimal digit");
            return nullptr;
        }
    }
    for (Py_ssize_t index = 0; index < high_size; ++index) {
        if (static_cast<unsigned char>(high[index]) > max_decimal_digit) {
            PyErr_SetString(PyExc_ValueError, "invalid high decimal digit");
            return nullptr;
        }
    }
    // The canonical all-zero collar has logical width one with no stored
    // edge or run. Its only digit is implicit, so no source byte exists.
    if (low_size == 0 && run == 0 && high_size == 0) {
        return PyLong_FromLong(0);
    }
    alignas(tile_width) std::uint8_t digits[tile_width] = {};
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

PyObject *pack_value(PyObject * /*module*/, PyObject *args) {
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
    if (count < 0 || count > tile_width || value >= tile_value_limit) {
        PyErr_SetString(PyExc_ValueError, "decimal tile width must be 0..16");
        return nullptr;
    }
    alignas(tile_width) std::uint8_t digits[tile_width] = {};
    for (int index = 0; index < count; ++index) {
        digits[index] = static_cast<std::uint8_t>(value % decimal_radix);
        value /= decimal_radix;
    }
    if (value != 0) {
        PyErr_SetString(PyExc_ValueError,
                        "decimal tile value exceeds its width");
        return nullptr;
    }
    return PyLong_FromUnsignedLongLong(pack_digits(digits));
}

PyObject *unpack_word(PyObject * /*module*/, PyObject *args) {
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
    PyObject *result = PyTuple_New(tile_width);
    if (result == nullptr) {
        return nullptr;
    }
    for (int index = 0; index < tile_width; ++index) {
        const unsigned digit = value & 15U;
        if (digit > max_decimal_digit) {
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

PyObject *render_word(PyObject * /*module*/, PyObject *args) {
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
    if (count < 1 || count > tile_width) {
        PyErr_SetString(PyExc_ValueError, "decimal tile width must be 1..16");
        return nullptr;
    }
    char output[tile_width];
    for (int index = 0; index < count; ++index) {
        const unsigned digit = value & 15U;
        if (digit > max_decimal_digit) {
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

struct ArcState {
    int leading_digit = 0;
    int magnitude = 0;
    int residue = 0;
    int entry = 0;
    int signed_offset = 0;
    int anchor = 0;
    int period = 0;
    int prefix[decimal_radix] = {};
    int entering = -1;
    int displacement = 0;
    int multiplier = 0;
    int seam = 0;
    int tick = 0;
    int headroom = 0;
    int constant_numerator = 0;
    int immediate = 0;
    int next_f = 0;
    int next_x = 0;
    int fork = -1;
    int advance = 0;
};

bool parse_arc(PyObject *args, ArcState &state) {
    PyObject *raw_f = nullptr;
    PyObject *raw_x = nullptr;
    PyObject *raw_r = nullptr;
    PyObject *raw_entry = nullptr;
    if (PyArg_ParseTuple(args, "OOOO:weighted_arc", &raw_f, &raw_x, &raw_r,
                         &raw_entry) == 0) {
        return false;
    }
    if (!PyLong_CheckExact(raw_f) || !PyLong_CheckExact(raw_x) ||
        !PyLong_CheckExact(raw_r) || !PyLong_CheckExact(raw_entry)) {
        PyErr_SetString(PyExc_TypeError,
                        "weighted arc requires exact integer coordinates");
        return false;
    }
    const long f_long = PyLong_AsLong(raw_f);
    const long x_long = PyLong_AsLong(raw_x);
    const long r_long = PyLong_AsLong(raw_r);
    const long entry_long = PyLong_AsLong(raw_entry);
    if (PyErr_Occurred() != nullptr) {
        return false;
    }
    if (f_long < 1 || f_long > max_decimal_digit || entry_long < 0 ||
        entry_long > 1 || x_long < ((entry_long != 0) ? 0 : 1) ||
        x_long > ((entry_long != 0) ? entry_base_limit + f_long
                                    : near_headroom_limit) ||
        r_long < 0 || r_long > near_headroom_limit) {
        PyErr_SetString(PyExc_ValueError,
                        "weighted arc chart is outside its admitted envelope");
        return false;
    }
    state.leading_digit = static_cast<int>(f_long);
    state.magnitude = static_cast<int>(x_long);
    state.residue = static_cast<int>(r_long);
    state.entry = static_cast<int>(entry_long);
    return true;
}

bool build_arc_orbit(ArcState &state) {
    state.signed_offset = state.entry != 0 ? state.magnitude : -state.magnitude;
    const int divisor = std::gcd(state.leading_digit, decimal_radix);
    state.anchor = positive_mod(state.signed_offset, divisor);
    state.period = decimal_radix / divisor;
    for (int index = 0; index < state.period; ++index) {
        const int digit =
            (state.anchor + (index * state.leading_digit)) % decimal_radix;
        if (digit == positive_mod(state.signed_offset, decimal_radix)) {
            state.entering = index;
        }
        state.prefix[index] = state.displacement;
        state.displacement += (decimal_radix * digit) + state.leading_digit;
    }
    if (state.entering < 0 || state.displacement % state.period != 0 ||
        state.residue < 0 || state.residue >= state.displacement ||
        ((state.entry == 0) && state.residue != 0)) {
        PyErr_SetString(PyExc_ValueError,
                        "weighted arc residue does not match its orbit");
        return false;
    }
    state.multiplier = state.displacement / state.period;
    return true;
}

bool transport_arc(ArcState &state) {
    state.headroom = state.magnitude;
    state.constant_numerator = state.multiplier;
    state.immediate = static_cast<int>(
        (state.entry == 0) &&
        state.magnitude <= (state.leading_digit < max_decimal_digit ? 1 : 0));
    if (state.immediate == 0) {
        state.seam = positive_mod(state.signed_offset - state.residue -
                                      state.prefix[state.entering],
                                  state.displacement);
        // Prefixes increase strictly; the earliest crossing wins.
        int first = 0;
        const int threshold = state.displacement - state.seam -
                              (state.leading_digit < max_decimal_digit ? 1 : 0);
        for (int index = 0; index < state.period; ++index) {
            if (state.prefix[index] >= threshold) {
                first = index - state.period;
                break;
            }
        }
        state.tick = first - 1;
        const int period_quotient = floor_div(state.tick, state.period);
        const int index = state.tick - (period_quotient * state.period);
        state.headroom = -(state.seam + (period_quotient * state.displacement) +
                           state.prefix[index]);
        const int difference = state.signed_offset - state.residue -
                               state.seam - state.prefix[state.entering];
        if (difference % state.displacement != 0) {
            PyErr_SetString(PyExc_ArithmeticError,
                            "weighted arc transport does not close");
            return false;
        }
        const int start =
            ((difference / state.displacement) * state.period) + state.entering;
        state.constant_numerator =
            ((state.tick - start + 1) * state.multiplier) - state.residue;
        if ((state.entry == 0) && state.constant_numerator <= 0) {
            PyErr_SetString(PyExc_ArithmeticError,
                            "weighted arc has nonpositive Near duration");
            return false;
        }
    }
    if (state.headroom < 1 || state.headroom > near_headroom_limit) {
        PyErr_SetString(PyExc_ArithmeticError,
                        "weighted arc has invalid seam headroom");
        return false;
    }
    return true;
}

bool receive_arc(ArcState &state) {
    const int digit = positive_mod(-state.headroom, decimal_radix);
    const int low = (decimal_radix * digit) + state.leading_digit;
    int increment = 0;
    if (state.leading_digit < max_decimal_digit) {
        if (state.headroom > low + 1) {
            increment = low;
        } else if (state.headroom == low + 1) {
            state.fork = state.leading_digit + 1;
        } else {
            increment = low + 1;
        }
    } else if (state.headroom > low) {
        increment = low;
    } else if (state.headroom <= (decimal_radix * digit) + 1) {
        increment = (decimal_radix * digit) + 1;
    } else {
        state.fork = 0;
    }
    if (state.fork < 0) {
        state.next_f = (state.leading_digit % max_decimal_digit) + 1;
        state.next_x = increment - state.headroom;
        state.advance =
            static_cast<int>(state.leading_digit == max_decimal_digit);
        if (state.next_x < 0 ||
            state.next_x > entry_base_limit + state.next_f) {
            PyErr_SetString(PyExc_ArithmeticError,
                            "weighted arc has invalid receiving chart");
            return false;
        }
    }
    return true;
}

PyObject *weighted_arc(PyObject * /*module*/, PyObject *args) {
    ArcState state;
    if (!parse_arc(args, state) || !build_arc_orbit(state) ||
        !transport_arc(state) || !receive_arc(state)) {
        return nullptr;
    }
    // The ordered fourteen fields retain the physical chart and affine action.
    return Py_BuildValue("(iiiiiiiiiiiiii)", state.anchor, state.seam,
                         state.period, state.displacement, state.tick,
                         state.headroom, state.next_f, state.next_x, state.fork,
                         state.advance, state.entry, state.constant_numerator,
                         state.multiplier, state.immediate);
}

PyObject *backend(PyObject * /*module*/, PyObject * /*args*/) {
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
