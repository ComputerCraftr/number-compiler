#ifndef NUMBER_COMPILER_NATIVE_PRIME_WORDRAM_BAND_HPP
#define NUMBER_COMPILER_NATIVE_PRIME_WORDRAM_BAND_HPP

#include "prime_context.hpp"
#include <Python.h> // IWYU pragma: keep
#include <patchlevel.h>
#include <tupleobject.h>
#if PY_VERSION_HEX >= 0x030e0000
#include <refcount.h>
#endif
#include <array>
#include <cstddef>
#include <cstdint>
#include <new>
#include <unordered_map>
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
#include <immintrin.h>
#endif
#if defined(__aarch64__) && (defined(__GNUC__) || defined(__clang__))
#include <arm_neon.h>
#endif

namespace {
// Included by balanced_count.cpp. SIMD is a terminal of the signed band action,
// not a scheduler over physical wheel positions. All arithmetic is in Z/2^64
// for rank packets and Z/8 for selected Hermite coefficients.
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
#define NC_PRIME_AVX2 1
#else
#define NC_PRIME_AVX2 0
#endif
#if defined(__aarch64__) && (defined(__GNUC__) || defined(__clang__))
#define NC_PRIME_NEON 1
#else
#define NC_PRIME_NEON 0
#endif

int wordram_isa(bool portable) {
    if (portable)
        return 0;
#if NC_PRIME_AVX2
    if (__builtin_cpu_supports("avx2"))
        return 1;
#endif
#if NC_PRIME_NEON
    return 2;
#endif
    return 0;
}
#if NC_PRIME_AVX2
__attribute__((target("avx2"))) U dot16_avx(const V &a, const V &b) {
    __m256i sum = _mm256_setzero_si256();
    for (int i = 0; i < 16; i += 4) {
        auto x =
            _mm256_loadu_si256(reinterpret_cast<const __m256i *>(a.data() + i));
        auto y =
            _mm256_loadu_si256(reinterpret_cast<const __m256i *>(b.data() + i));
        auto low = _mm256_mul_epu32(x, y);
        auto cross =
            _mm256_add_epi64(_mm256_mul_epu32(_mm256_srli_epi64(x, 32), y),
                             _mm256_mul_epu32(x, _mm256_srli_epi64(y, 32)));
        sum = _mm256_add_epi64(
            sum, _mm256_add_epi64(low, _mm256_slli_epi64(cross, 32)));
    }
    U out[4];
    _mm256_storeu_si256(reinterpret_cast<__m256i *>(out), sum);
    return out[0] + out[1] + out[2] + out[3];
}
__attribute__((target("avx2"))) void
hermite_lanes_avx(const uint16_t *w, const uint16_t *e, uint16_t m, uint16_t v,
                  uint16_t *mass, uint16_t *val) {
    auto W = _mm256_loadu_si256(reinterpret_cast<const __m256i *>(w));
    auto E = _mm256_loadu_si256(reinterpret_cast<const __m256i *>(e));
    auto M = _mm256_set1_epi16(m), A = _mm256_set1_epi16(v),
         mask = _mm256_set1_epi16(7);
    _mm256_storeu_si256(reinterpret_cast<__m256i *>(mass),
                        _mm256_and_si256(_mm256_mullo_epi16(W, M), mask));
    _mm256_storeu_si256(
        reinterpret_cast<__m256i *>(val),
        _mm256_and_si256(_mm256_mullo_epi16(
                             W, _mm256_add_epi16(A, _mm256_mullo_epi16(M, E))),
                         mask));
}
#endif
#if NC_PRIME_NEON
U dot16_neon(const V &a, const V &b) {
    uint64x2_t sum = vdupq_n_u64(0);
    for (int i = 0; i < 16; i += 2) {
        auto x = vld1q_u64(reinterpret_cast<const uint64_t *>(a.data() + i));
        auto y = vld1q_u64(reinterpret_cast<const uint64_t *>(b.data() + i));
        auto xl = vmovn_u64(x), yl = vmovn_u64(y), xh = vshrn_n_u64(x, 32),
             yh = vshrn_n_u64(y, 32);
        auto low = vmull_u32(xl, yl);
        auto cross = vaddq_u64(vmull_u32(xh, yl), vmull_u32(xl, yh));
        sum = vaddq_u64(sum, vaddq_u64(low, vshlq_n_u64(cross, 32)));
    }
    return vgetq_lane_u64(sum, 0) + vgetq_lane_u64(sum, 1);
}
void hermite_lanes_neon(const uint16_t *w, const uint16_t *e, uint16_t m,
                        uint16_t v, uint16_t *mass, uint16_t *val) {
    for (int i = 0; i < 16; i += 8) {
        auto W = vld1q_u16(w + i), E = vld1q_u16(e + i), M = vdupq_n_u16(m),
             A = vdupq_n_u16(v), mask = vdupq_n_u16(7);
        vst1q_u16(mass + i, vandq_u16(vmulq_u16(W, M), mask));
        vst1q_u16(val + i,
                  vandq_u16(vmulq_u16(W, vaddq_u16(A, vmulq_u16(M, E))), mask));
    }
}
#endif
U dot16(const V &a, const V &b, int isa) {
#if NC_PRIME_AVX2
    if (isa == 1)
        return dot16_avx(a, b);
#endif
#if NC_PRIME_NEON
    if (isa == 2)
        return dot16_neon(a, b);
#endif
    U out = 0;
    for (std::size_t i = 0; i < 16; ++i)
        out += a[i] * b[i];
    return out;
}
void hermite_lanes(const uint16_t *w, const uint16_t *e, uint16_t m, uint16_t v,
                   uint16_t *mass, uint16_t *val, int isa) {
#if NC_PRIME_AVX2
    if (isa == 1) {
        hermite_lanes_avx(w, e, m, v, mass, val);
        return;
    }
#endif
#if NC_PRIME_NEON
    if (isa == 2) {
        hermite_lanes_neon(w, e, m, v, mass, val);
        return;
    }
#endif
    for (int i = 0; i < 16; ++i) {
        mass[i] = (w[i] * m) & 7;
        val[i] = (w[i] * (v + m * e[i])) & 7;
    }
}

// One bounded suffix action, projected across every demanded interval in one
// call. No loop over the width of any interval or over its wheel periods.
PyObject *wheel_band_packet(PyObject *, PyObject *args) {
    PyObject *factors, *cuts;
    int portable;
    if (!PyArg_ParseTuple(args, "OOp", &factors, &cuts, &portable))
        return nullptr;
    if (!PyTuple_CheckExact(factors) || !PyTuple_CheckExact(cuts) ||
        PyTuple_GET_SIZE(factors) > 4 || PyTuple_GET_SIZE(cuts) > 128) {
        PyErr_SetString(PyExc_ValueError, "invalid bounded prime band packet");
        return nullptr;
    }
    V products{}, signs{};
    products[0] = 1;
    signs[0] = 1;
    std::size_t n = 1;
    for (Py_ssize_t j = 0; j < PyTuple_GET_SIZE(factors); ++j) {
        U f = PyLong_AsUnsignedLongLong(PyTuple_GET_ITEM(factors, j));
        if (PyErr_Occurred())
            return nullptr;
        if (f < 2 || f > 1000000) {
            PyErr_SetString(PyExc_ValueError, "invalid suffix factor");
            return nullptr;
        }
        for (std::size_t i = 0; i < n; ++i) {
            if (products[i] > UINT64_MAX / f) {
                PyErr_SetString(PyExc_OverflowError, "suffix product overflow");
                return nullptr;
            }
            products[n + i] = products[i] * f;
            signs[n + i] = 0 - signs[i];
        }
        n *= 2;
    }
    int isa = wordram_isa(portable);
    auto *result = PyTuple_New(PyTuple_GET_SIZE(cuts));
    if (!result)
        return nullptr;
    for (Py_ssize_t j = 0; j < PyTuple_GET_SIZE(cuts); ++j) {
        auto *pair = PyTuple_GET_ITEM(cuts, j);
        U lo, hi;
        if (!PyArg_ParseTuple(pair, "KK", &lo, &hi)) {
            Py_DECREF(result);
            return nullptr;
        }
        if (lo > hi) {
            Py_DECREF(result);
            PyErr_SetString(PyExc_ValueError, "reversed rank cut");
            return nullptr;
        }
        V values{};
        for (std::size_t i = 0; i < n; ++i) {
            U x = lo / products[i], y = hi / products[i];
            values[i] = (wheel.rank(y) - wheel.rank(y / 11)) -
                        (wheel.rank(x) - wheel.rank(x / 11));
        }
        U z = dot16(values, signs, isa);
        if (z > hi - lo) {
            Py_DECREF(result);
            PyErr_SetString(PyExc_RuntimeError, "band response outside extent");
            return nullptr;
        }
        auto *v = PyLong_FromUnsignedLongLong(z);
        if (!v) {
            Py_DECREF(result);
            return nullptr;
        }
        PyTuple_SET_ITEM(result, j, v);
    }
    return Py_BuildValue("(Ni)", result, isa);
}

constexpr uint16_t odd_unit[8] = {1, 1, 1, 3, 3, 7, 7, 1};
struct BinStep {
    uint8_t br, qp, up;
    uint16_t w;
};
BinStep bin_step(unsigned jd, unsigned jp, unsigned br, unsigned qp,
                 unsigned up, unsigned t, bool first, int sigma) {
    unsigned u = 0, w = 1;
    for (unsigned k = 0; k < 4; ++k) {
        int z = int((t >> k) & 1) - int((jd >> k) & 1) - int(br);
        u |= unsigned(z & 1) << k;
        br = z < 0;
        if (br)
            w = (2 * w) & 7;
    }
    unsigned a = qp + (t << 2), b = jp + (jd << 2), c = up + (u << 2);
    for (unsigned k = first ? 2 : 0; k < 4; ++k)
        w = (w * odd_unit[(a >> k) & 7] * odd_unit[(b >> k) & 7] *
             odd_unit[(c >> k) & 7]) &
            7;
    if (first && sigma == -1 && (u & 1))
        w = (8 - w) & 7;
    return {uint8_t(br), uint8_t(t >> 2), uint8_t(u >> 2), uint16_t(w)};
}
unsigned bin_flush(unsigned qp, unsigned jp, unsigned up) {
    return (odd_unit[qp] * odd_unit[jp] * odd_unit[up] * odd_unit[qp >> 1] *
            odd_unit[jp >> 1] * odd_unit[up >> 1]) &
           7;
}
// Product automaton key: carry class (6 bits), lower-bound subtraction
// borrow, previous two q/u bits, upper-bound borrow, and fixed wheel phase.
// It contains no rank, fuel, index history or physical occurrence list.
U state_key(unsigned c, unsigned br, unsigned qp, unsigned up, unsigned ub,
            unsigned phase) {
    return c | (U(br) << 6) | (U(qp) << 7) | (U(up) << 9) | (U(ub) << 11) |
           (U(phase) << 12);
}
using HMap = std::unordered_map<U, uint16_t>;

PyObject *hermite_band_packet(PyObject *, PyObject *args) {
    const char *tr0, *em0, *bd0, *jd0, *mask0;
    Py_ssize_t nt, ne, nb, nj, np;
    int tail, sigma, signed_mode, portable;
    U work, states;
    if (!PyArg_ParseTuple(args, "y#y#y#y#y#iippKK", &tr0, &nt, &em0, &ne, &bd0,
                          &nb, &jd0, &nj, &mask0, &np, &tail, &sigma,
                          &signed_mode, &portable, &work, &states))
        return nullptr;
    auto *tr = reinterpret_cast<const uint8_t *>(tr0);
    auto *em = reinterpret_cast<const uint8_t *>(em0);
    auto *bd = reinterpret_cast<const uint8_t *>(bd0);
    auto *jd = reinterpret_cast<const uint8_t *>(jd0);
    auto *mask = reinterpret_cast<const uint8_t *>(mask0);
    if (nt < 16 || nt > 64 * 16 || nt % 16 || ne != nt || nb < 1 || nb != nj ||
        np < 1 || np > 2310 || tail < 0 || tail > 7 ||
        (sigma != 1 && sigma != -1) || states > 1000000) {
        PyErr_SetString(PyExc_ValueError, "invalid Hermite band packet");
        return nullptr;
    }
    for (Py_ssize_t i = 0; i < nt; ++i)
        if (tr[i] >= nt / 16 || em[i] > 7) {
            PyErr_SetString(PyExc_ValueError, "invalid carry transfer");
            return nullptr;
        }
    for (Py_ssize_t i = 0; i < nb; ++i)
        if (bd[i] > 15 || jd[i] > 15) {
            PyErr_SetString(PyExc_ValueError, "invalid radix digit");
            return nullptr;
        }
    Budget budget(work, states, 0, 0);
    Status status = OK;
    U result = 0, transitions = 0, layers = 0, vector_groups = 0;
    int isa = wordram_isa(portable);
    try {
        // Two sparse frontiers retain semantic residual states only.
        HMap cur, next;
        budget.reserve(1);
        cur.emplace(0, uint16_t(signed_mode ? ((tail & 1) ? 7 : 1)
                                            : (1 | (tail << 3))));
        unsigned jp = 0, power = 1 % unsigned(np);
        for (Py_ssize_t k = 0; k < nb; ++k) {
            // Build the bounded arithmetic digit transfer once per demand
            // digit, not once per carry/phase state.
            budget.tick(512);
            std::array<BinStep, 512> table;
            for (unsigned br = 0; br < 2; ++br)
                for (unsigned qp = 0; qp < 4; ++qp)
                    for (unsigned up = 0; up < 4; ++up)
                        for (unsigned t = 0; t < 16; ++t)
                            table[(((br * 4 + qp) * 4 + up) * 16 + t)] =
                                bin_step(jd[k], jp, br, qp, up, t, k == 0,
                                         sigma);
            for (const auto &[key, v] : cur) {
                budget.tick(16);
                transitions += 16;
                // Every issued phase is reduced modulo the checked np <= 2310.
                unsigned c = key & 63, br = (key >> 6) & 1, qp = (key >> 7) & 3,
                         up = (key >> 9) & 3, ub = (key >> 11) & 1,
                         phase = static_cast<unsigned>(key >> 12);
                unsigned offset = ((br * 4 + qp) * 4 + up) * 16;
                uint16_t weights[16], emission[16], mass[16], val[16];
                for (unsigned t = 0; t < 16; ++t) {
                    unsigned e = em[c * 16 + t];
                    weights[t] = table[offset + t].w;
                    emission[t] = static_cast<uint16_t>(e);
                    if (signed_mode && e & 1)
                        weights[t] = (8 - weights[t]) & 7;
                }
                hermite_lanes(weights, emission, v & 7, v >> 3, mass, val, isa);
                ++vector_groups;
                for (unsigned t = 0; t < 16; ++t) {
                    unsigned m = mass[t], a = signed_mode ? 0 : val[t];
                    if (!m && !a)
                        continue;
                    auto b = table[offset + t];
                    U id = state_key(tr[c * 16 + t], b.br, b.qp, b.up,
                                     int(bd[k]) - int(t) - int(ub) < 0,
                                     (phase + power * t) % unsigned(np));
                    auto it = next.find(id);
                    if (it == next.end()) {
                        budget.reserve(1);
                        next.emplace(id, uint16_t(m | (a << 3)));
                    } else
                        it->second =
                            uint16_t((((it->second & 7) + m) & 7) |
                                     ((((it->second >> 3) + a) & 7) << 3));
                }
            }
            budget.release(cur.size());
            cur.clear();
            for (auto it = next.begin(); it != next.end();) {
                if (!it->second) {
                    it = next.erase(it);
                    budget.release(1);
                } else
                    ++it;
            }
            cur.swap(next);
            jp = jd[k] >> 2;
            power = power * 16 % unsigned(np);
            ++layers;
            if (cur.empty())
                break;
        }
        for (const auto &[key, v] : cur) {
            budget.tick();
            if (((key >> 6) & 1) || ((key >> 11) & 1) || !mask[key >> 12])
                continue;
            result =
                (result +
                 unsigned(mask[key >> 12]) *
                     (signed_mode ? (unsigned(v) & 7U) : (unsigned(v) >> 3U)) *
                     bin_flush((key >> 7) & 3, jp, (key >> 9) & 3)) &
                7;
        }
    } catch (const Refusal &e) {
        status = e.status;
        result = 0;
    } catch (const std::bad_alloc &) {
        status = STATES;
        result = 0;
    } catch (...) {
        status = INVALID;
        result = 0;
    }
    return Py_BuildValue("(iKKKKKKi)", int(status), result, budget.s.work,
                         budget.s.peak, transitions, layers, vector_groups,
                         isa);
}

} // namespace
#endif
