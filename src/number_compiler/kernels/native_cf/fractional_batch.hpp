#pragma once
// Bounded checkpoint-scale native guard. Only actual affine coefficients,
// directed endpoint enclosures, and exact domain bounds are retained.
#include "../native_common/python_unsigned_limbs.hpp"
#include "fractional_section.hpp"
#include <Python.h>
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#if defined(__SIZEOF_INT128__) && PY_VERSION_HEX >= 0x030D0000
namespace number_compiler {
namespace fractional_batch_detail {
using U = std::uint64_t;
constexpr unsigned B = 488, limit_max = 300, words = 8;
// The input guard puts both endpoints in [0, 2^(B-1)].  Every admitted
// section has i <= l <= g, u <= g and u <= 2*i + 2^k, with
// i <= g - 2^k.  Its inlet guard gives g*lo >= l*2^B, so the
// subtraction is nonnegative, and its upper guard keeps the directed
// rounded endpoint in the same half-grid.  Check the entire generated
// atlas, not merely the rows reached by a particular request.
constexpr bool section_bounds(unsigned k, U g, U i, U l, U u) {
    const U m = U{1} << k;
    return i <= g - m && i <= l && l <= g && u <= g && u <= 2 * i + m;
}
constexpr bool atlas_bounds() {
    using namespace fractional_section_detail;
    if (a12.size == 0)
        return false;
    for (unsigned j = 0; j < a12.size; ++j) {
        const auto &r = a12.rows[j];
        if (!section_bounds(12, pow3(12), r.i, r.l, r.u))
            return false;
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
static_assert(limit_max % 5 == 0 && 8 * (limit_max / 5) + 1 < words * 64);
static_assert(fractional_section_detail::pow3(5) < (U{1} << 8));
static_assert(fractional_section_detail::pow3(12) < (U{1} << 20));
static_assert(B + 20 < words * 64 && B > 62 && limit_max < B);
struct Big {
    native::Limbs<words> a{};
    static Big single(U v, unsigned shift = 0) {
        Big b;
        const unsigned p = shift / 64, k = shift % 64;
        b.a[p] = v << k;
        if (k && p + 1 < words)
            b.a[p + 1] = v >> (64 - k);
        return b;
    }
    Big mul(U k) const {
        Big b;
        U carry = 0;
        for (unsigned j = 0; j < words; ++j) {
            b.a[j] = native::multiply_add(a[j], k, carry);
        }
        return b;
    }
    Big add(const Big &b) const {
        Big c;
        U carry = 0;
        for (unsigned j = 0; j < words; ++j) {
            c.a[j] = native::add(a[j], b.a[j], carry);
        }
        return c;
    }
    Big sub(const Big &b) const {
        Big c;
        U borrow = 0;
        for (unsigned j = 0; j < words; ++j) {
            c.a[j] = native::subtract(a[j], b.a[j], borrow);
        }
        return c;
    }
    Big shr(unsigned k) const {
        Big c;
        for (unsigned j = 0; j + 1 < words; ++j)
            c.a[j] = (a[j] >> k) | (a[j + 1] << (64 - k));
        c.a.back() = a.back() >> k;
        return c;
    }
    bool operator<(const Big &b) const {
        for (unsigned j = words; j > 0; --j) {
            if (a[j - 1] != b.a[j - 1])
                return a[j - 1] < b.a[j - 1];
        }
        return false;
    }
    U top62(bool ceil) const {
        constexpr unsigned cut = B - 62, p = cut / 64, k = cut % 64;
        U x = (a[p] >> k) | (a[p + 1] << (64 - k));
        if (ceil) {
            U lost = a[p] & ((U{1} << k) - 1);
            for (unsigned j = 0; j < p; ++j)
                lost |= a[j];
            x += lost != 0;
        }
        return x;
    }
};
inline bool read(PyObject *x, Big &v) {
    if (!PyLong_CheckExact(x)) {
        PyErr_SetString(PyExc_TypeError, "exact integer required");
        return false;
    }
    auto n = native::read_unsigned_limbs(x, v.a);
    if (n < 0)
        return false;
    if (n > static_cast<Py_ssize_t>(sizeof(v.a))) {
        PyErr_SetString(PyExc_OverflowError,
                        "batch coordinate exceeds bounded precision");
        return false;
    }
    return true;
}
inline PyObject *write(const Big &v) {
    return native::write_unsigned_limbs(v.a);
}
struct R {
    Big lo, hi, gain = Big::single(1), innovation{}, lower{},
                upper = Big::single(1);
    unsigned n = 0, charts = 0, scalars = 0;
    void compose(unsigned k, U g, U i, U l, U u) {
        auto offset = Big::single(i, B);
        lo = lo.mul(g).sub(offset).shr(k);
        hi = hi.mul(g).sub(offset).add(Big::single((U{1} << k) - 1)).shr(k);
        auto gi = innovation.mul(g);
        lower = std::max(lower.mul(g), gi.add(Big::single(l, n)));
        upper = std::min(upper.mul(g), gi.mul(2).add(Big::single(u, n)));
        innovation = gi.add(Big::single(i, n));
        gain = gain.mul(g);
        n += k;
    }
};
inline R eval(Big lo, Big hi, unsigned n, bool atlas) {
    using namespace fractional_section_detail;
    R r{lo, hi};
    const auto scale = Big::single(1, B);
    while (r.n < n) {
        if (atlas && n - r.n >= 12) {
            const auto *v = a12.select(r.lo.top62(false), r.hi.top62(true));
            if (v) {
                r.compose(12, pow3(12), v->i, v->l, v->u);
                ++r.charts;
                continue;
            }
        }
        if (!(scale < r.hi.mul(3))) {
            if (n - r.n >= 2 && !(scale.mul(2) < r.hi.mul(9))) {
                r.compose(2, 9, 0, 0, 4);
                r.scalars += 2;
            } else {
                r.compose(1, 3, 0, 0, 2);
                ++r.scalars;
            }
        } else if (!(r.lo.mul(3) < scale)) {
            if (n - r.n >= 2) {
                r.compose(2, 9, 3, 3, 9);
                r.scalars += 2;
            } else {
                r.compose(1, 3, 1, 1, 3);
                ++r.scalars;
            }
        } else
            break;
    }
    return r;
}
} // namespace fractional_batch_detail
inline PyObject *fractional_batch(PyObject *, PyObject *args) {
    using namespace fractional_batch_detail;
    if constexpr (std::endian::native != std::endian::little) {
        PyErr_SetString(PyExc_NotImplementedError,
                        "batch requires little endian");
        return nullptr;
    }
    PyObject *l = nullptr, *h = nullptr, *b = nullptr;
    int atlas = 1, diagnostic = 0;
    if (!PyArg_ParseTuple(args, "OOO|pp", &l, &h, &b, &atlas, &diagnostic))
        return nullptr;
    Big lo, hi;
    if (!read(l, lo) || !read(h, hi))
        return nullptr;
    if (!PyLong_CheckExact(b)) {
        PyErr_SetString(PyExc_TypeError, "exact integer required");
        return nullptr;
    }
    auto n = PyLong_AsUnsignedLong(b);
    if (PyErr_Occurred())
        return nullptr;
    if (hi < lo || Big::single(1, B - 1) < hi || n > limit_max) {
        PyErr_SetString(PyExc_ValueError, "invalid batch dyadic bounds");
        return nullptr;
    }
    const R r = eval(lo, hi, static_cast<unsigned>(n), atlas);
    PyObject *result = PyTuple_New(diagnostic ? 9 : 7);
    if (!result)
        return nullptr;
    const std::array<Big, 7> values{
        Big::single(r.n), r.gain, r.innovation, r.lower, r.upper, r.lo, r.hi};
    for (unsigned j = 0; j < 7; ++j) {
        auto *v = write(values[j]);
        if (!v) {
            Py_DECREF(result);
            return nullptr;
        }
        PyTuple_SET_ITEM(result, j, v);
    }
    if (diagnostic) {
        auto *c = PyLong_FromUnsignedLong(r.charts);
        auto *s = PyLong_FromUnsignedLong(r.scalars);
        if (!c || !s) {
            Py_XDECREF(c);
            Py_XDECREF(s);
            Py_DECREF(result);
            return nullptr;
        }
        PyTuple_SET_ITEM(result, 7, c);
        PyTuple_SET_ITEM(result, 8, s);
    }
    return result;
}
} // namespace number_compiler
#endif
