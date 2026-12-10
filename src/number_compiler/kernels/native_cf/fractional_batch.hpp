#ifndef NUMBER_COMPILER_FRACTIONAL_BATCH_HPP
#define NUMBER_COMPILER_FRACTIONAL_BATCH_HPP
// Bounded checkpoint-scale native guard. Only actual affine coefficients,
// directed endpoint enclosures, and exact domain bounds are retained.
#include "../native_common/python_unsigned_limbs.hpp"
#include "../native_common/unsigned_limbs.hpp"
#include "fractional_section.hpp"
#include <Python.h>
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <patchlevel.h>
#if defined(__SIZEOF_INT128__) && PY_VERSION_HEX >= 0x030D0000
namespace number_compiler {
namespace fractional_batch_detail {
using U = std::uint64_t;
constexpr unsigned grid_bits = 488, limit_max = 300, words = 8;
// Write B for grid_bits. The input guard puts both endpoints in [0, 2^(B-1)].
// Every admitted
// section has i <= l <= g, u <= g and u <= 2*i + 2^k, with
// i <= g - 2^k.  Its inlet guard gives g*lo >= l*2^B, so the
// subtraction is nonnegative, and its upper guard keeps the directed
// rounded endpoint in the same half-grid.  Check the entire generated
// atlas, not merely the rows reached by a particular request.
constexpr bool section_bounds(unsigned exponent, U gain, U innovation, U lower,
                              U upper) {
    const U scale = U{1} << exponent;
    return innovation <= gain - scale && innovation <= lower && lower <= gain &&
           upper <= gain && upper <= (2 * innovation) + scale;
}
constexpr bool atlas_bounds() {
    using namespace fractional_section_detail;
    if (a12.size == 0) {
        return false;
    }
    for (unsigned index = 0; index < a12.size; ++index) {
        const auto &row = a12.rows[index];
        if (!section_bounds(12, pow3(12), row.i, row.l, row.u)) {
            return false;
        }
    }
    return true;
}
static_assert(atlas_bounds());
static_assert(section_bounds(1, 3, 0, 0, 2));
static_assert(section_bounds(1, 3, 1, 1, 3));
static_assert(section_bounds(2, 9, 0, 0, 4));
static_assert(section_bounds(2, 9, 3, 3, 9));
// At tick n, I <= G-2^n and L,U <= G, with G=3^n.  Composition
// therefore uses coefficients below 2*3^300 < 2^481 (3^5 < 2^8).
// Endpoint intermediates need fewer than B+20 bits because 3^12 < 2^20.
// These checks are independent of the external input-size checks in read().
static_assert(limit_max % 5 == 0 && (8 * (limit_max / 5)) + 1 < words * 64);
static_assert(fractional_section_detail::pow3(5) < (U{1} << 8U));
static_assert(fractional_section_detail::pow3(12) < (U{1} << 20U));
static_assert(grid_bits + 20 < words * 64 && grid_bits > 62 &&
              limit_max < grid_bits);
struct Big {
    native::Limbs<words> a{};
    static Big single(U value, unsigned shift = 0) {
        Big result;
        const unsigned word_index = shift / 64, bit_offset = shift % 64;
        result.a[word_index] = value << bit_offset;
        if ((bit_offset != 0U) && word_index + 1 < words) {
            result.a[word_index + 1] = value >> (64 - bit_offset);
        }
        return result;
    }
    Big mul(U factor) const {
        Big result;
        U carry = 0;
        for (unsigned index = 0; index < words; ++index) {
            result.a[index] = native::multiply_add(a[index], factor, carry);
        }
        return result;
    }
    Big add(const Big &other) const {
        Big result;
        U carry = 0;
        for (unsigned index = 0; index < words; ++index) {
            result.a[index] = native::add(a[index], other.a[index], carry);
        }
        return result;
    }
    Big sub(const Big &other) const {
        Big result;
        U borrow = 0;
        for (unsigned index = 0; index < words; ++index) {
            result.a[index] =
                native::subtract(a[index], other.a[index], borrow);
        }
        return result;
    }
    Big shr(unsigned shift) const {
        Big result;
        for (unsigned index = 0; index + 1 < words; ++index) {
            result.a[index] =
                (a[index] >> shift) | (a[index + 1] << (64 - shift));
        }
        result.a.back() = a.back() >> shift;
        return result;
    }
    bool operator<(const Big &other) const {
        for (unsigned index = words; index > 0; --index) {
            if (a[index - 1] != other.a[index - 1]) {
                return a[index - 1] < other.a[index - 1];
            }
        }
        return false;
    }
    U top62(bool ceil) const {
        constexpr unsigned cut = grid_bits - 62, word_index = cut / 64,
                           bit_offset = cut % 64;
        U result = (a[word_index] >> bit_offset) |
                   (a[word_index + 1] << (64 - bit_offset));
        if (ceil) {
            U lost = a[word_index] & ((U{1} << bit_offset) - 1);
            for (unsigned index = 0; index < word_index; ++index) {
                lost |= a[index];
            }
            result += static_cast<U>(lost != 0);
        }
        return result;
    }
};
inline bool read(PyObject *object, Big &value) {
    if (!PyLong_CheckExact(object)) {
        PyErr_SetString(PyExc_TypeError, "exact integer required");
        return false;
    }
    auto byte_count = native::read_unsigned_limbs(object, value.a);
    if (byte_count < 0) {
        return false;
    }
    if (byte_count > static_cast<Py_ssize_t>(sizeof(value.a))) {
        PyErr_SetString(PyExc_OverflowError,
                        "batch coordinate exceeds bounded precision");
        return false;
    }
    return true;
}
inline PyObject *write(const Big &value) {
    return native::write_unsigned_limbs(value.a);
}
struct R {
    Big lo, hi, gain = Big::single(1), innovation{}, lower{},
                upper = Big::single(1);
    unsigned n = 0, charts = 0, scalars = 0;
    void compose(unsigned exponent, U section_gain, U section_innovation,
                 U section_lower, U section_upper) {
        auto offset = Big::single(section_innovation, grid_bits);
        lo = lo.mul(section_gain).sub(offset).shr(exponent);
        hi = hi.mul(section_gain)
                 .sub(offset)
                 .add(Big::single((U{1} << exponent) - 1))
                 .shr(exponent);
        auto gi = innovation.mul(section_gain);
        lower = std::max(lower.mul(section_gain),
                         gi.add(Big::single(section_lower, n)));
        upper = std::min(upper.mul(section_gain),
                         gi.mul(2).add(Big::single(section_upper, n)));
        innovation = gi.add(Big::single(section_innovation, n));
        gain = gain.mul(section_gain);
        n += exponent;
    }
};
inline R eval(Big lo, Big hi, unsigned horizon, bool atlas) {
    using namespace fractional_section_detail;
    R result{lo, hi};
    const auto scale = Big::single(1, grid_bits);
    while (result.n < horizon) {
        if (atlas && horizon - result.n >= 12) {
            const auto *section =
                a12.select(result.lo.top62(false), result.hi.top62(true));
            if (section != nullptr) {
                result.compose(12, pow3(12), section->i, section->l,
                               section->u);
                ++result.charts;
                continue;
            }
        }
        if (!(scale < result.hi.mul(3))) {
            if (horizon - result.n >= 2 && !(scale.mul(2) < result.hi.mul(9))) {
                result.compose(2, 9, 0, 0, 4);
                result.scalars += 2;
            } else {
                result.compose(1, 3, 0, 0, 2);
                ++result.scalars;
            }
        } else if (!(result.lo.mul(3) < scale)) {
            if (horizon - result.n >= 2) {
                result.compose(2, 9, 3, 3, 9);
                result.scalars += 2;
            } else {
                result.compose(1, 3, 1, 1, 3);
                ++result.scalars;
            }
        } else {
            break;
        }
    }
    return result;
}
} // namespace fractional_batch_detail
inline PyObject *fractional_batch([[maybe_unused]] PyObject *module,
                                  PyObject *args) {
    using namespace fractional_batch_detail;
    if constexpr (std::endian::native != std::endian::little) {
        PyErr_SetString(PyExc_NotImplementedError,
                        "batch requires little endian");
        return nullptr;
    }
    PyObject *lower_object = nullptr, *upper_object = nullptr,
             *horizon_object = nullptr;
    int atlas = 1, diagnostic = 0;
    if (PyArg_ParseTuple(args, "OOO|pp", &lower_object, &upper_object,
                         &horizon_object, &atlas, &diagnostic) == 0) {
        return nullptr;
    }
    Big lo, hi;
    if (!read(lower_object, lo) || !read(upper_object, hi)) {
        return nullptr;
    }
    if (!PyLong_CheckExact(horizon_object)) {
        PyErr_SetString(PyExc_TypeError, "exact integer required");
        return nullptr;
    }
    auto horizon = PyLong_AsUnsignedLong(horizon_object);
    if (PyErr_Occurred() != nullptr) {
        return nullptr;
    }
    if (hi < lo || Big::single(1, grid_bits - 1) < hi || horizon > limit_max) {
        PyErr_SetString(PyExc_ValueError, "invalid batch dyadic bounds");
        return nullptr;
    }
    const R receipt = eval(lo, hi, static_cast<unsigned>(horizon), atlas != 0);
    PyObject *result = PyTuple_New((diagnostic != 0) ? 9 : 7);
    if (result == nullptr) {
        return nullptr;
    }
    const std::array<Big, 7> values{
        Big::single(receipt.n), receipt.gain, receipt.innovation, receipt.lower,
        receipt.upper,          receipt.lo,   receipt.hi,
    };
    for (unsigned index = 0; index < 7; ++index) {
        auto *item = write(values[index]);
        if (item == nullptr) {
            Py_DECREF(result);
            return nullptr;
        }
        PyTuple_SET_ITEM(result, index, item);
    }
    if (diagnostic != 0) {
        auto *chart_count = PyLong_FromUnsignedLong(receipt.charts);
        auto *scalar_count = PyLong_FromUnsignedLong(receipt.scalars);
        if ((chart_count == nullptr) || (scalar_count == nullptr)) {
            Py_XDECREF(chart_count);
            Py_XDECREF(scalar_count);
            Py_DECREF(result);
            return nullptr;
        }
        PyTuple_SET_ITEM(result, 7, chart_count);
        PyTuple_SET_ITEM(result, 8, scalar_count);
    }
    return result;
}
} // namespace number_compiler
#endif
#endif
