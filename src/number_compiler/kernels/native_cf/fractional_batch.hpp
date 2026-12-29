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
#ifdef __SIZEOF_INT128__
namespace number_compiler {
namespace fractional_batch_detail {
using U = std::uint64_t;
using fractional_section_detail::a12;
using fractional_section_detail::pow3;
using fractional_section_detail::scale_bits;
using native::limb_width_bits;
constexpr unsigned grid_bits = 488;
constexpr unsigned limit_max = 300;
constexpr unsigned words = 8;
constexpr unsigned atlas_steps = 12;
constexpr unsigned atlas_gain_bits = 20;
constexpr unsigned chunk_steps = 5;
constexpr unsigned chunk_bits = 8;
struct Section {
    unsigned exponent;
    U gain;
    U innovation;
    U lower;
    U upper;
};
constexpr Section low_one{1, 3, 0, 0, 2};
constexpr Section high_one{1, 3, 1, 1, 3};
constexpr Section low_two{2, 9, 0, 0, 4};
constexpr Section high_two{2, 9, 3, 3, 9};
// Write B for grid_bits. The input guard puts both endpoints in [0, 2^(B-1)].
// Every admitted
// section has i <= l <= g, u <= g and u <= 2*i + 2^k, with
// i <= g - 2^k.  Its inlet guard gives g*lo >= l*2^B, so the
// subtraction is nonnegative, and its upper guard keeps the directed
// rounded endpoint in the same half-grid.  Check the entire generated
// atlas, not merely the rows reached by a particular request.
constexpr bool section_bounds(Section section) {
    const auto [exponent, gain, innovation, lower, upper] = section;
    const U scale = U{1} << exponent;
    return innovation <= gain - scale && innovation <= lower && lower <= gain &&
           upper <= gain && upper <= (2 * innovation) + scale;
}
constexpr bool atlas_bounds() {
    if (a12.size == 0) {
        return false;
    }
    for (unsigned index = 0; index < a12.size; ++index) {
        const auto &row = a12.rows[index];
        if (!section_bounds(
                {atlas_steps, pow3(atlas_steps), row.i, row.l, row.u})) {
            return false;
        }
    }
    return true;
}
static_assert(atlas_bounds());
static_assert(section_bounds(low_one));
static_assert(section_bounds(high_one));
static_assert(section_bounds(low_two));
static_assert(section_bounds(high_two));
// At tick n, I <= G-2^n and L,U <= G, with G=3^n.  Composition
// therefore uses coefficients below 2*3^300 < 2^481 (3^5 < 2^8).
// Endpoint intermediates need fewer than B+20 bits because 3^12 < 2^20.
// These checks are independent of the external input-size checks in read().
static_assert(limit_max % chunk_steps == 0 &&
              (chunk_bits * (limit_max / chunk_steps)) + 1 <
                  words * limb_width_bits);
static_assert(pow3(chunk_steps) < (U{1} << chunk_bits));
static_assert(pow3(atlas_steps) < (U{1} << atlas_gain_bits));
static_assert(grid_bits + atlas_gain_bits < words * limb_width_bits &&
              grid_bits > scale_bits && limit_max < grid_bits);
struct Big {
    native::Limbs<words> a{};
    struct Offset {
        unsigned bits;
    };
    static Big single(U value, Offset offset = {0}) {
        const unsigned shift = offset.bits;
        Big result;
        const unsigned word_index = shift / limb_width_bits;
        const unsigned bit_offset = shift % limb_width_bits;
        result.a[word_index] = value << bit_offset;
        if ((bit_offset != 0U) && word_index + 1 < words) {
            result.a[word_index + 1] = value >> (limb_width_bits - bit_offset);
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
                native::subtract({a[index], other.a[index]}, borrow);
        }
        return result;
    }
    Big shr(unsigned shift) const {
        Big result;
        for (unsigned index = 0; index + 1 < words; ++index) {
            result.a[index] = (a[index] >> shift) |
                              (a[index + 1] << (limb_width_bits - shift));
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
        constexpr unsigned cut = grid_bits - scale_bits;
        constexpr unsigned word_index = cut / limb_width_bits;
        constexpr unsigned bit_offset = cut % limb_width_bits;
        U result = (a[word_index] >> bit_offset) |
                   (a[word_index + 1] << (limb_width_bits - bit_offset));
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
    Big lo, hi, gain = Big::single(1);
    Big innovation{};
    Big lower{};
    Big upper = Big::single(1);
    unsigned n = 0, charts = 0, scalars = 0;
    void compose(Section section) {
        const auto [exponent, section_gain, section_innovation, section_lower,
                    section_upper] = section;
        auto offset = Big::single(section_innovation, {grid_bits});
        lo = lo.mul(section_gain).sub(offset).shr(exponent);
        hi = hi.mul(section_gain)
                 .sub(offset)
                 .add(Big::single((U{1} << exponent) - 1))
                 .shr(exponent);
        auto gi = innovation.mul(section_gain);
        lower = std::max(lower.mul(section_gain),
                         gi.add(Big::single(section_lower, {n})));
        upper = std::min(upper.mul(section_gain),
                         gi.mul(2).add(Big::single(section_upper, {n})));
        innovation = gi.add(Big::single(section_innovation, {n}));
        gain = gain.mul(section_gain);
        n += exponent;
    }
};
inline R eval(Big lo, Big hi, unsigned horizon, bool atlas) {
    R result{lo, hi};
    const auto scale = Big::single(1, {grid_bits});
    while (result.n < horizon) {
        if (atlas && horizon - result.n >= atlas_steps) {
            const auto *section =
                a12.select(result.lo.top62(false), result.hi.top62(true));
            if (section != nullptr) {
                result.compose({
                    atlas_steps,
                    pow3(atlas_steps),
                    section->i,
                    section->l,
                    section->u,
                });
                ++result.charts;
                continue;
            }
        }
        if (!(scale < result.hi.mul(3))) {
            if (horizon - result.n >= 2 &&
                !(scale.mul(2) < result.hi.mul(low_two.gain))) {
                result.compose(low_two);
                result.scalars += 2;
            } else {
                result.compose(low_one);
                ++result.scalars;
            }
        } else if (!(result.lo.mul(3) < scale)) {
            if (horizon - result.n >= 2) {
                result.compose(high_two);
                result.scalars += 2;
            } else {
                result.compose(high_one);
                ++result.scalars;
            }
        } else {
            break;
        }
    }
    return result;
}
} // namespace fractional_batch_detail
inline PyObject *fractional_batch(PyObject * /*module*/, PyObject *args) {
    using fractional_batch_detail::Big;
    using fractional_batch_detail::eval;
    using fractional_batch_detail::grid_bits;
    using fractional_batch_detail::limit_max;
    using fractional_batch_detail::R;
    using fractional_batch_detail::read;
    using fractional_batch_detail::write;
    if constexpr (std::endian::native != std::endian::little) {
        PyErr_SetString(PyExc_NotImplementedError,
                        "batch requires little endian");
        return nullptr;
    }
    PyObject *lower_object = nullptr;
    PyObject *upper_object = nullptr;
    PyObject *horizon_object = nullptr;
    int atlas = 1;
    int diagnostic = 0;
    if (PyArg_ParseTuple(args, "OOO|pp", &lower_object, &upper_object,
                         &horizon_object, &atlas, &diagnostic) == 0) {
        return nullptr;
    }
    Big lo;
    Big hi;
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
    if (hi < lo || Big::single(1, {grid_bits - 1}) < hi ||
        horizon > limit_max) {
        PyErr_SetString(PyExc_ValueError, "invalid batch dyadic bounds");
        return nullptr;
    }
    const R receipt = eval(lo, hi, static_cast<unsigned>(horizon), atlas != 0);
    constexpr unsigned field_count = 7;
    constexpr unsigned diagnostic_count = 2;
    PyObject *result = PyTuple_New(
        (diagnostic != 0) ? field_count + diagnostic_count : field_count);
    if (result == nullptr) {
        return nullptr;
    }
    const std::array<Big, field_count> values{
        Big::single(receipt.n), receipt.gain, receipt.innovation, receipt.lower,
        receipt.upper,          receipt.lo,   receipt.hi,
    };
    for (unsigned index = 0; index < values.size(); ++index) {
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
        PyTuple_SET_ITEM(result, field_count, chart_count);
        PyTuple_SET_ITEM(result, field_count + 1, scalar_count);
    }
    return result;
}
} // namespace number_compiler
#endif
#endif
