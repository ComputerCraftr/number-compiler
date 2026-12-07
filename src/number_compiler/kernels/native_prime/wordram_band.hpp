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
    if (portable) {
        return 0;
    }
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
__attribute__((target("avx2"))) U dot16_avx(const V &left, const V &right) {
    __m256i sum = _mm256_setzero_si256();
    for (int lane_index = 0; lane_index < 16; lane_index += 4) {
        auto left_lanes = _mm256_loadu_si256(
            reinterpret_cast<const __m256i *>(left.data() + lane_index));
        auto right_lanes = _mm256_loadu_si256(
            reinterpret_cast<const __m256i *>(right.data() + lane_index));
        auto low = _mm256_mul_epu32(left_lanes, right_lanes);
        auto cross = _mm256_add_epi64(
            _mm256_mul_epu32(_mm256_srli_epi64(left_lanes, 32), right_lanes),
            _mm256_mul_epu32(left_lanes, _mm256_srli_epi64(right_lanes, 32)));
        sum = _mm256_add_epi64(
            sum, _mm256_add_epi64(low, _mm256_slli_epi64(cross, 32)));
    }
    U out[4];
    _mm256_storeu_si256(reinterpret_cast<__m256i *>(out), sum);
    return out[0] + out[1] + out[2] + out[3];
}
__attribute__((target("avx2"))) void
hermite_lanes_avx(const uint16_t *weights, const uint16_t *emissions,
                  uint16_t mass_scale, uint16_t value_offset, uint16_t *mass,
                  uint16_t *values) {
    auto lane_weights =
        _mm256_loadu_si256(reinterpret_cast<const __m256i *>(weights));
    auto lane_emissions =
        _mm256_loadu_si256(reinterpret_cast<const __m256i *>(emissions));
    auto mass_factor = _mm256_set1_epi16(mass_scale),
         value_factor = _mm256_set1_epi16(value_offset),
         mask = _mm256_set1_epi16(7);
    _mm256_storeu_si256(
        reinterpret_cast<__m256i *>(mass),
        _mm256_and_si256(_mm256_mullo_epi16(lane_weights, mass_factor), mask));
    _mm256_storeu_si256(
        reinterpret_cast<__m256i *>(values),
        _mm256_and_si256(
            _mm256_mullo_epi16(
                lane_weights,
                _mm256_add_epi16(
                    value_factor,
                    _mm256_mullo_epi16(mass_factor, lane_emissions))),
            mask));
}
#endif
#if NC_PRIME_NEON
U dot16_neon(const V &left, const V &right) {
    uint64x2_t sum = vdupq_n_u64(0);
    for (int lane_index = 0; lane_index < 16; lane_index += 2) {
        auto left_lanes = vld1q_u64(
            reinterpret_cast<const uint64_t *>(left.data() + lane_index));
        auto right_lanes = vld1q_u64(
            reinterpret_cast<const uint64_t *>(right.data() + lane_index));
        auto xl = vmovn_u64(left_lanes), yl = vmovn_u64(right_lanes),
             xh = vshrn_n_u64(left_lanes, 32),
             yh = vshrn_n_u64(right_lanes, 32);
        auto low = vmull_u32(xl, yl);
        auto cross = vaddq_u64(vmull_u32(xh, yl), vmull_u32(xl, yh));
        sum = vaddq_u64(sum, vaddq_u64(low, vshlq_n_u64(cross, 32)));
    }
    return vgetq_lane_u64(sum, 0) + vgetq_lane_u64(sum, 1);
}
void hermite_lanes_neon(const uint16_t *weights, const uint16_t *emissions,
                        uint16_t mass_scale, uint16_t value_offset,
                        uint16_t *mass, uint16_t *values) {
    for (int lane_index = 0; lane_index < 16; lane_index += 8) {
        auto lane_weights = vld1q_u16(weights + lane_index),
             lane_emissions = vld1q_u16(emissions + lane_index),
             mass_factor = vdupq_n_u16(mass_scale),
             value_factor = vdupq_n_u16(value_offset), mask = vdupq_n_u16(7);
        vst1q_u16(mass + lane_index,
                  vandq_u16(vmulq_u16(lane_weights, mass_factor), mask));
        vst1q_u16(values + lane_index,
                  vandq_u16(vmulq_u16(lane_weights,
                                      vaddq_u16(value_factor,
                                                vmulq_u16(mass_factor,
                                                          lane_emissions))),
                            mask));
    }
}
#endif
U dot16(const V &left, const V &right, int isa) {
#if NC_PRIME_AVX2
    if (isa == 1)
        return dot16_avx(left, right);
#endif
#if NC_PRIME_NEON
    if (isa == 2) {
        return dot16_neon(left, right);
    }
#endif
    U out = 0;
    for (std::size_t index = 0; index < 16; ++index) {
        out += left[index] * right[index];
    }
    return out;
}
void hermite_lanes(const uint16_t *weights, const uint16_t *emissions,
                   uint16_t mass_scale, uint16_t value_offset, uint16_t *mass,
                   uint16_t *values, int isa) {
#if NC_PRIME_AVX2
    if (isa == 1) {
        hermite_lanes_avx(weights, emissions, mass_scale, value_offset, mass,
                          values);
        return;
    }
#endif
#if NC_PRIME_NEON
    if (isa == 2) {
        hermite_lanes_neon(weights, emissions, mass_scale, value_offset, mass,
                           values);
        return;
    }
#endif
    for (int index = 0; index < 16; ++index) {
        mass[index] = (static_cast<unsigned>(weights[index]) * mass_scale) & 7U;
        values[index] = (static_cast<unsigned>(weights[index]) *
                         (value_offset + (static_cast<unsigned>(mass_scale) *
                                          emissions[index]))) &
                        7U;
    }
}

// One bounded suffix action, projected across every demanded interval in one
// call. No loop over the width of any interval or over its wheel periods.
PyObject *wheel_band_packet(PyObject * /*unused*/, PyObject *args) {
    PyObject *factors, *cuts;
    int portable;
    if (PyArg_ParseTuple(args, "OOp", &factors, &cuts, &portable) == 0) {
        return nullptr;
    }
    if (!PyTuple_CheckExact(factors) || !PyTuple_CheckExact(cuts) ||
        PyTuple_GET_SIZE(factors) > 4 || PyTuple_GET_SIZE(cuts) > 128) {
        PyErr_SetString(PyExc_ValueError, "invalid bounded prime band packet");
        return nullptr;
    }
    V products{}, signs{};
    products[0] = 1;
    signs[0] = 1;
    std::size_t product_count = 1;
    for (Py_ssize_t position = 0; position < PyTuple_GET_SIZE(factors);
         ++position) {
        U factor =
            PyLong_AsUnsignedLongLong(PyTuple_GET_ITEM(factors, position));
        if (PyErr_Occurred() != nullptr) {
            return nullptr;
        }
        if (factor < 2 || factor > 1000000) {
            PyErr_SetString(PyExc_ValueError, "invalid suffix factor");
            return nullptr;
        }
        for (std::size_t index = 0; index < product_count; ++index) {
            if (products[index] > UINT64_MAX / factor) {
                PyErr_SetString(PyExc_OverflowError, "suffix product overflow");
                return nullptr;
            }
            products[product_count + index] = products[index] * factor;
            signs[product_count + index] = 0 - signs[index];
        }
        product_count *= 2;
    }
    int isa = wordram_isa(portable != 0);
    auto *result = PyTuple_New(PyTuple_GET_SIZE(cuts));
    if (result == nullptr) {
        return nullptr;
    }
    for (Py_ssize_t position = 0; position < PyTuple_GET_SIZE(cuts);
         ++position) {
        auto *pair = PyTuple_GET_ITEM(cuts, position);
        U lo, hi;
        if (PyArg_ParseTuple(pair, "KK", &lo, &hi) == 0) {
            Py_DECREF(result);
            return nullptr;
        }
        if (lo > hi) {
            Py_DECREF(result);
            PyErr_SetString(PyExc_ValueError, "reversed rank cut");
            return nullptr;
        }
        V values{};
        for (std::size_t index = 0; index < product_count; ++index) {
            U lower_quotient = lo / products[index],
              upper_quotient = hi / products[index];
            values[index] =
                (wheel.rank(upper_quotient) - wheel.rank(upper_quotient / 11)) -
                (wheel.rank(lower_quotient) - wheel.rank(lower_quotient / 11));
        }
        U response = dot16(values, signs, isa);
        if (response > hi - lo) {
            Py_DECREF(result);
            PyErr_SetString(PyExc_RuntimeError, "band response outside extent");
            return nullptr;
        }
        auto *item = PyLong_FromUnsignedLongLong(response);
        if (item == nullptr) {
            Py_DECREF(result);
            return nullptr;
        }
        PyTuple_SET_ITEM(result, position, item);
    }
    return Py_BuildValue("(Ni)", result, isa);
}

constexpr uint16_t odd_unit[8] = {1, 1, 1, 3, 3, 7, 7, 1};
struct BinStep {
    uint8_t br, qp, up;
    uint16_t w;
};
BinStep bin_step(unsigned jd, unsigned jp, unsigned br, unsigned qp,
                 unsigned up, unsigned digit, bool first, int sigma) {
    unsigned difference = 0, weight = 1;
    for (unsigned bit_index = 0; bit_index < 4; ++bit_index) {
        int difference_bit = int((digit >> bit_index) & 1U) -
                             int((jd >> bit_index) & 1U) - int(br);
        difference |= (static_cast<unsigned>(difference_bit) & 1U) << bit_index;
        br = static_cast<unsigned int>(difference_bit < 0);
        if (br != 0U) {
            weight = (2 * weight) & 7U;
        }
    }
    unsigned quotient_digits = qp + (digit << 2U),
             input_digits = jp + (jd << 2U),
             difference_digits = up + (difference << 2U);
    for (unsigned bit_index = first ? 2 : 0; bit_index < 4; ++bit_index) {
        weight = (weight * odd_unit[(quotient_digits >> bit_index) & 7U] *
                  odd_unit[(input_digits >> bit_index) & 7U] *
                  odd_unit[(difference_digits >> bit_index) & 7U]) &
                 7U;
    }
    if (first && sigma == -1 && ((difference & 1U) != 0U)) {
        weight = (8 - weight) & 7U;
    }
    return {uint8_t(br), uint8_t(digit >> 2U), uint8_t(difference >> 2U),
            uint16_t(weight)};
}
unsigned bin_flush(unsigned qp, unsigned jp, unsigned up) {
    return (static_cast<unsigned>(odd_unit[qp]) * odd_unit[jp] * odd_unit[up] *
            odd_unit[qp >> 1U] * odd_unit[jp >> 1U] * odd_unit[up >> 1U]) &
           7U;
}
// Product automaton key: carry class (6 bits), lower-bound subtraction
// borrow, previous two q/u bits, upper-bound borrow, and fixed wheel phase.
// It contains no rank, fuel, index history or physical occurrence list.
U state_key(unsigned carry_class, unsigned br, unsigned qp, unsigned up,
            unsigned ub, unsigned phase) {
    return carry_class | (U(br) << 6U) | (U(qp) << 7U) | (U(up) << 9U) |
           (U(ub) << 11U) | (U(phase) << 12U);
}
using HMap = std::unordered_map<U, uint16_t>;

PyObject *hermite_band_packet(PyObject * /*unused*/, PyObject *args) {
    const char *tr0, *em0, *bd0, *jd0, *mask0;
    Py_ssize_t nt, ne, nb, nj, np;
    int tail, sigma, signed_mode, portable;
    U work, states;
    if (PyArg_ParseTuple(args, "y#y#y#y#y#iippKK", &tr0, &nt, &em0, &ne, &bd0,
                         &nb, &jd0, &nj, &mask0, &np, &tail, &sigma,
                         &signed_mode, &portable, &work, &states) == 0) {
        return nullptr;
    }
    const auto *tr = reinterpret_cast<const uint8_t *>(tr0);
    const auto *em = reinterpret_cast<const uint8_t *>(em0);
    const auto *bd = reinterpret_cast<const uint8_t *>(bd0);
    const auto *jd = reinterpret_cast<const uint8_t *>(jd0);
    const auto *mask = reinterpret_cast<const uint8_t *>(mask0);
    if (nt < 16 || nt > Py_ssize_t{64} * 16 || ((nt % 16) != 0) || ne != nt ||
        nb < 1 || nb != nj || np < 1 || np > 2310 || tail < 0 || tail > 7 ||
        (sigma != 1 && sigma != -1) || states > 1000000) {
        PyErr_SetString(PyExc_ValueError, "invalid Hermite band packet");
        return nullptr;
    }
    for (Py_ssize_t index = 0; index < nt; ++index) {
        if (tr[index] >= nt / 16 || em[index] > 7) {
            PyErr_SetString(PyExc_ValueError, "invalid carry transfer");
            return nullptr;
        }
    }
    for (Py_ssize_t index = 0; index < nb; ++index) {
        if (bd[index] > 15 || jd[index] > 15) {
            PyErr_SetString(PyExc_ValueError, "invalid radix digit");
            return nullptr;
        }
    }
    Budget budget(work, states, 0, 0);
    Status status = OK;
    U result = 0, transitions = 0, layers = 0, vector_groups = 0;
    int isa = wordram_isa(portable != 0);
    try {
        // Two sparse frontiers retain semantic residual states only.
        HMap cur, next;
        budget.reserve(1);
        const auto tail_bits = static_cast<unsigned>(tail);
        uint16_t initial = static_cast<uint16_t>(1U | (tail_bits << 3U));
        if (signed_mode != 0) {
            initial = (tail_bits & 1U) != 0U ? 7U : 1U;
        }
        cur.emplace(0, initial);
        unsigned jp = 0, power = 1 % unsigned(np);
        for (Py_ssize_t digit_index = 0; digit_index < nb; ++digit_index) {
            // Build the bounded arithmetic digit transfer once per demand
            // digit, not once per carry/phase state.
            budget.tick(512);
            std::array<BinStep, 512> table;
            for (unsigned br = 0; br < 2; ++br) {
                for (unsigned qp = 0; qp < 4; ++qp) {
                    for (unsigned up = 0; up < 4; ++up) {
                        for (unsigned digit = 0; digit < 16; ++digit) {
                            table[((((((br * 4) + qp) * 4) + up) * 16) +
                                   digit)] =
                                bin_step(jd[digit_index], jp, br, qp, up, digit,
                                         digit_index == 0, sigma);
                        }
                    }
                }
            }
            for (const auto &[key, packed_response] : cur) {
                budget.tick(16);
                transitions += 16;
                // Every issued phase is reduced modulo the checked np <= 2310.
                unsigned carry_class = key & 63U, br = (key >> 6U) & 1U,
                         qp = (key >> 7U) & 3U, up = (key >> 9U) & 3U,
                         ub = (key >> 11U) & 1U,
                         phase = static_cast<unsigned>(key >> 12U);
                unsigned offset = ((((br * 4) + qp) * 4) + up) * 16;
                uint16_t weights[16], emission[16], mass[16], val[16];
                for (unsigned digit = 0; digit < 16; ++digit) {
                    unsigned emitted = em[(carry_class * 16) + digit];
                    weights[digit] = table[offset + digit].w;
                    emission[digit] = static_cast<uint16_t>(emitted);
                    if ((signed_mode != 0) && ((emitted & 1U) != 0U)) {
                        weights[digit] =
                            (8U - static_cast<unsigned>(weights[digit])) & 7U;
                    }
                }
                hermite_lanes(weights, emission,
                              static_cast<uint16_t>(
                                  static_cast<unsigned>(packed_response) & 7U),
                              static_cast<uint16_t>(
                                  static_cast<unsigned>(packed_response) >> 3U),
                              mass, val, isa);
                ++vector_groups;
                for (unsigned digit = 0; digit < 16; ++digit) {
                    unsigned mass_value = mass[digit],
                             value_term = (signed_mode != 0) ? 0 : val[digit];
                    if ((mass_value == 0U) && (value_term == 0U)) {
                        continue;
                    }
                    auto step = table[offset + digit];
                    U id = state_key(
                        tr[(carry_class * 16) + digit], step.br, step.qp,
                        step.up,
                        static_cast<unsigned int>(
                            int(bd[digit_index]) - int(digit) - int(ub) < 0),
                        (phase + (power * digit)) % unsigned(np));
                    auto it = next.find(id);
                    if (it == next.end()) {
                        budget.reserve(1);
                        next.emplace(id,
                                     uint16_t(mass_value | (value_term << 3U)));
                    } else {
                        it->second = uint16_t(
                            (((static_cast<unsigned>(it->second) & 7U) +
                              mass_value) &
                             7U) |
                            ((((static_cast<unsigned>(it->second) >> 3U) +
                               value_term) &
                              7U)
                             << 3U));
                    }
                }
            }
            budget.release(cur.size());
            cur.clear();
            for (auto it = next.begin(); it != next.end();) {
                if (it->second == 0U) {
                    it = next.erase(it);
                    budget.release(1);
                } else {
                    ++it;
                }
            }
            cur.swap(next);
            jp = jd[digit_index] >> 2U;
            power = power * 16 % unsigned(np);
            ++layers;
            if (cur.empty()) {
                break;
            }
        }
        for (const auto &[key, packed_response] : cur) {
            budget.tick();
            if ((((key >> 6U) & 1U) != 0U) || (((key >> 11U) & 1U) != 0U) ||
                (mask[key >> 12U] == 0U)) {
                continue;
            }
            result =
                (result +
                 (U(mask[key >> 12U]) *
                  ((signed_mode != 0) ? (unsigned(packed_response) & 7U)
                                      : (unsigned(packed_response) >> 3U)) *
                  bin_flush((key >> 7U) & 3U, jp, (key >> 9U) & 3U))) &
                7U;
        }
    } catch (const Refusal &error) {
        status = error.status;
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
