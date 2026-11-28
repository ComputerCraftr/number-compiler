#pragma once
// Bounded checkpoint-scale native guard. Only actual affine coefficients,
// directed endpoint enclosures, and exact domain bounds are retained.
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
using V = unsigned __int128;
constexpr unsigned B = 488, limit_max = 300, words = 8;
struct Big {
    std::array<U, words> a{};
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
            V p = V(a[j]) * k + carry;
            b.a[j] = U(p);
            carry = U(p >> 64);
        }
        return b;
    }
    Big add(const Big &b) const {
        Big c;
        U carry = 0;
        for (unsigned j = 0; j < words; ++j) {
            V p = V(a[j]) + b.a[j] + carry;
            c.a[j] = U(p);
            carry = U(p >> 64);
        }
        return c;
    }
    Big sub(const Big &b) const {
        Big c;
        U borrow = 0;
        for (unsigned j = 0; j < words; ++j) {
            V s = V(b.a[j]) + borrow;
            c.a[j] = a[j] - U(s);
            borrow = V(a[j]) < s;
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
    constexpr int flags = Py_ASNATIVEBYTES_LITTLE_ENDIAN |
                          Py_ASNATIVEBYTES_UNSIGNED_BUFFER |
                          Py_ASNATIVEBYTES_REJECT_NEGATIVE;
    auto n = PyLong_AsNativeBytes(x, v.a.data(), sizeof(v.a), flags);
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
    return PyLong_FromUnsignedNativeBytes(v.a.data(), sizeof(v.a),
                                          Py_ASNATIVEBYTES_LITTLE_ENDIAN);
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
