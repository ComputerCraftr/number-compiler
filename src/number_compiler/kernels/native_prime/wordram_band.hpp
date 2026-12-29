#ifndef NUMBER_COMPILER_NATIVE_PRIME_WORDRAM_BAND_HPP
#define NUMBER_COMPILER_NATIVE_PRIME_WORDRAM_BAND_HPP

#include "prime_context.hpp"
#include <Python.h>
#include <array>
#include <cstddef>
#include <cstdint>
#include <new>
#include <unordered_map>
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
#include <cstring>
#endif
#if defined(__aarch64__) && (defined(__GNUC__) || defined(__clang__))
#include <arm_neon.h>
#endif

namespace {
constexpr unsigned kResidueMask = 7U;
constexpr unsigned kUpShift = 9U;
constexpr unsigned kPhaseShift = 12U;
constexpr unsigned kUpperBorrowShift = 11U;
constexpr unsigned kBorrowShift = 6U;
constexpr int kDigitLanes = 16;
constexpr unsigned kResidueModulus = 8U;
constexpr unsigned kCarryMask = 63U;
constexpr int kDigitTableSize = 512;
constexpr int kMaxDigit = 15;
constexpr int kMaxResidue = 7;
constexpr int kMaxFactor = 1000000;
constexpr int kMaxStates = 1000000;
constexpr int kMaxPhases = 2310;
constexpr int kMaxCarryClasses = 64;
constexpr unsigned kQpShift = 7U;
constexpr int kResidueModulusInt = 8;
constexpr int kWheelPrime = 11;
constexpr int kMaxCuts = 128;
constexpr int kNeonLanes = 8;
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
    if (__builtin_cpu_supports("avx2")) {
        return 1;
    }
#endif
#if NC_PRIME_NEON
    return 2;
#endif
    return 0;
}
struct LaneInput {
    const uint16_t *weights;
    const uint16_t *emissions;
    uint16_t mass_scale;
    uint16_t value_offset;
    uint16_t *mass;
    uint16_t *values;
};
#if NC_PRIME_AVX2
__attribute__((target("avx2"))) U dot16_avx(const V &left, const V &right) {
    using Lanes = std::uint64_t __attribute__((vector_size(32)));
    Lanes sum{};
    for (std::size_t offset = 0; offset < kDigitLanes; offset += 4) {
        Lanes left_lanes{};
        Lanes right_lanes{};
        std::memcpy(&left_lanes, left.data() + offset, sizeof(left_lanes));
        std::memcpy(&right_lanes, right.data() + offset, sizeof(right_lanes));
        sum += left_lanes * right_lanes;
    }
    return sum[0] + sum[1] + sum[2] + sum[3];
}
__attribute__((target("avx2"))) void hermite_lanes_avx(LaneInput input) {
    const auto &[weights, emissions, mass_scale, value_offset, mass, values] =
        input;
    using Lanes = std::uint16_t __attribute__((vector_size(32)));
    Lanes lane_weights{};
    Lanes lane_emissions{};
    std::memcpy(&lane_weights, weights, sizeof(lane_weights));
    std::memcpy(&lane_emissions, emissions, sizeof(lane_emissions));
    const Lanes scaled = lane_weights * mass_scale;
    const Lanes masses = scaled & kResidueMask;
    const Lanes terms =
        ((lane_weights * value_offset) + (scaled * lane_emissions)) &
        kResidueMask;
    std::memcpy(mass, &masses, sizeof(masses));
    std::memcpy(values, &terms, sizeof(terms));
}
#endif
#if NC_PRIME_NEON
U dot16_neon(const V &left, const V &right) {
    uint64x2_t sum = vdupq_n_u64(0);
    for (int lane_index = 0; lane_index < kDigitLanes; lane_index += 2) {
        auto left_lanes = vld1q_u64(
            reinterpret_cast<const uint64_t *>(left.data() + lane_index));
        auto right_lanes = vld1q_u64(
            reinterpret_cast<const uint64_t *>(right.data() + lane_index));
        auto xl = vmovn_u64(left_lanes);
        auto yl = vmovn_u64(right_lanes);
        auto xh = vshrn_n_u64(left_lanes, 32);
        auto yh = vshrn_n_u64(right_lanes, 32);
        auto low = vmull_u32(xl, yl);
        auto cross = vaddq_u64(vmull_u32(xh, yl), vmull_u32(xl, yh));
        sum = vaddq_u64(sum, vaddq_u64(low, vshlq_n_u64(cross, 32)));
    }
    return vgetq_lane_u64(sum, 0) + vgetq_lane_u64(sum, 1);
}
void hermite_lanes_neon(LaneInput input) {
    const auto &[weights, emissions, mass_scale, value_offset, mass, values] =
        input;
    for (int lane_index = 0; lane_index < kDigitLanes;
         lane_index += kNeonLanes) {
        auto lane_weights = vld1q_u16(weights + lane_index);
        auto lane_emissions = vld1q_u16(emissions + lane_index);
        auto mass_factor = vdupq_n_u16(mass_scale);
        auto value_factor = vdupq_n_u16(value_offset);
        auto mask = vdupq_n_u16(kMaxResidue);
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
    if (isa == 1) {
        return dot16_avx(left, right);
    }
#endif
#if NC_PRIME_NEON
    if (isa == 2) {
        return dot16_neon(left, right);
    }
#endif
    U out = 0;
    for (std::size_t index = 0; index < kDigitLanes; ++index) {
        out += left[index] * right[index];
    }
    return out;
}
void hermite_lanes(const uint16_t *weights, const uint16_t *emissions,
                   uint16_t mass_scale, uint16_t value_offset, uint16_t *mass,
                   uint16_t *values, int isa) {
#if NC_PRIME_AVX2
    if (isa == 1) {
        hermite_lanes_avx(
            {weights, emissions, mass_scale, value_offset, mass, values});
        return;
    }
#endif
#if NC_PRIME_NEON
    if (isa == 2) {
        hermite_lanes_neon(
            {weights, emissions, mass_scale, value_offset, mass, values});
        return;
    }
#endif
    for (int index = 0; index < kDigitLanes; ++index) {
        mass[index] =
            (static_cast<unsigned>(weights[index]) * mass_scale) & kResidueMask;
        values[index] = (static_cast<unsigned>(weights[index]) *
                         (value_offset + (static_cast<unsigned>(mass_scale) *
                                          emissions[index]))) &
                        kResidueMask;
    }
}

// One bounded suffix action, projected across every demanded interval in one
// call. No loop over the width of any interval or over its wheel periods.
struct WheelProducts {
    V &products;
    V &signs;
    std::size_t &product_count;
};
bool wheel_products(PyObject *factors, WheelProducts output) {
    auto &[products, signs, product_count] = output;
    for (Py_ssize_t position = 0; position < PyTuple_GET_SIZE(factors);
         ++position) {
        U factor =
            PyLong_AsUnsignedLongLong(PyTuple_GetItem(factors, position));
        if (PyErr_Occurred() != nullptr) {
            return false;
        }
        if (factor < 2 || factor > kMaxFactor) {
            PyErr_SetString(PyExc_ValueError, "invalid suffix factor");
            return false;
        }
        for (std::size_t index = 0; index < product_count; ++index) {
            if (products[index] > UINT64_MAX / factor) {
                PyErr_SetString(PyExc_OverflowError, "suffix product overflow");
                return false;
            }
            products[product_count + index] = products[index] * factor;
            signs[product_count + index] = 0 - signs[index];
        }
        product_count *= 2;
    }
    return true;
}
PyObject *wheel_band_packet(PyObject * /*unused*/, PyObject *args) {
    PyObject *factors;
    PyObject *cuts;
    int portable;
    if (PyArg_ParseTuple(args, "OOp", &factors, &cuts, &portable) == 0) {
        return nullptr;
    }
    if (!PyTuple_CheckExact(factors) || !PyTuple_CheckExact(cuts) ||
        PyTuple_GET_SIZE(factors) > 4 || PyTuple_GET_SIZE(cuts) > kMaxCuts) {
        PyErr_SetString(PyExc_ValueError, "invalid bounded prime band packet");
        return nullptr;
    }
    V products{};
    V signs{};
    products[0] = 1;
    signs[0] = 1;
    std::size_t product_count = 1;
    if (!wheel_products(factors, {products, signs, product_count})) {
        return nullptr;
    }
    int isa = wordram_isa(portable != 0);
    auto *result = PyTuple_New(PyTuple_GET_SIZE(cuts));
    if (result == nullptr) {
        return nullptr;
    }
    for (Py_ssize_t position = 0; position < PyTuple_GET_SIZE(cuts);
         ++position) {
        auto *pair = PyTuple_GetItem(cuts, position);
        U lo;
        U hi;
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
            U lower_quotient = lo / products[index];
            U upper_quotient = hi / products[index];
            values[index] = (wheel.rank(upper_quotient) -
                             wheel.rank(upper_quotient / kWheelPrime)) -
                            (wheel.rank(lower_quotient) -
                             wheel.rank(lower_quotient / kWheelPrime));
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
struct BinInput {
    unsigned jd;
    unsigned jp;
    unsigned br;
    unsigned qp;
    unsigned up;
    unsigned digit;
    bool first;
    int sigma;
};
BinStep bin_step(BinInput input) {
    auto [jd, jp, br, qp, up, digit, first, sigma] = input;
    unsigned difference = 0;
    unsigned weight = 1;
    for (unsigned bit_index = 0; bit_index < 4; ++bit_index) {
        int difference_bit = int((digit >> bit_index) & 1U) -
                             int((jd >> bit_index) & 1U) - int(br);
        difference |= (static_cast<unsigned>(difference_bit) & 1U) << bit_index;
        br = static_cast<unsigned int>(difference_bit < 0);
        if (br != 0U) {
            weight = (2 * weight) & kResidueMask;
        }
    }
    unsigned quotient_digits = qp + (digit << 2U);
    unsigned input_digits = jp + (jd << 2U);
    unsigned difference_digits = up + (difference << 2U);
    for (unsigned bit_index = first ? 2 : 0; bit_index < 4; ++bit_index) {
        weight =
            (weight * odd_unit[(quotient_digits >> bit_index) & kResidueMask] *
             odd_unit[(input_digits >> bit_index) & kResidueMask] *
             odd_unit[(difference_digits >> bit_index) & kResidueMask]) &
            kResidueMask;
    }
    if (first && sigma == -1 && ((difference & 1U) != 0U)) {
        weight = (kResidueModulusInt - weight) & kResidueMask;
    }
    return {
        uint8_t(br),
        uint8_t(digit >> 2U),
        uint8_t(difference >> 2U),
        uint16_t(weight),
    };
}
unsigned bin_flush(unsigned qp, unsigned jp, unsigned up) {
    return (static_cast<unsigned>(odd_unit[qp]) * odd_unit[jp] * odd_unit[up] *
            odd_unit[qp >> 1U] * odd_unit[jp >> 1U] * odd_unit[up >> 1U]) &
           kResidueMask;
}
// Product automaton key: carry class (6 bits), lower-bound subtraction
// borrow, previous two q/u bits, upper-bound borrow, and fixed wheel phase.
// It contains no rank, fuel, index history or physical occurrence list.
U state_key(unsigned carry_class, unsigned br, unsigned qp, unsigned up,
            unsigned ub, unsigned phase) {
    return carry_class | (U(br) << kBorrowShift) | (U(qp) << kQpShift) |
           (U(up) << kUpShift) | (U(ub) << kUpperBorrowShift) |
           (U(phase) << kPhaseShift);
}
using HMap = std::unordered_map<U, uint16_t>;

struct TransitionContext {
    Budget &budget;
    U &transitions;
    U &vector_groups;
    const HMap &cur;
    HMap &next;
    const std::array<BinStep, kDigitTableSize> &table;
    const uint8_t *tr;
    const uint8_t *em;
    const uint8_t *bd;
    Py_ssize_t digit_index;
    Py_ssize_t np;
    unsigned power;
    int signed_mode;
    int isa;
};
void transfer_frontier(TransitionContext ctx) {
    auto &[budget, transitions, vector_groups, cur, next, table, tr, em, bd,
           digit_index, np, power, signed_mode, isa] = ctx;
    for (const auto &[key, packed_response] : cur) {
        budget.tick(kDigitLanes);
        transitions += kDigitLanes;
        // Every issued phase is reduced modulo the checked np <= 2310.
        unsigned carry_class = key & kCarryMask;
        unsigned br = (key >> kBorrowShift) & 1U;
        unsigned qp = (key >> kQpShift) & 3U;
        unsigned up = (key >> kUpShift) & 3U;
        unsigned ub = (key >> kUpperBorrowShift) & 1U;
        unsigned phase = static_cast<unsigned>(key >> kPhaseShift);
        unsigned offset = ((((br * 4) + qp) * 4) + up) * kDigitLanes;
        uint16_t weights[kDigitLanes];
        uint16_t emission[kDigitLanes];
        uint16_t mass[kDigitLanes];
        uint16_t val[kDigitLanes];
        for (unsigned digit = 0; digit < kDigitLanes; ++digit) {
            unsigned emitted = em[(carry_class * kDigitLanes) + digit];
            weights[digit] = table[offset + digit].w;
            emission[digit] = static_cast<uint16_t>(emitted);
            if ((signed_mode != 0) && ((emitted & 1U) != 0U)) {
                weights[digit] =
                    (kResidueModulus - static_cast<unsigned>(weights[digit])) &
                    kResidueMask;
            }
        }
        hermite_lanes(
            weights, emission,
            static_cast<uint16_t>(static_cast<unsigned>(packed_response) &
                                  kResidueMask),
            static_cast<uint16_t>(static_cast<unsigned>(packed_response) >> 3U),
            mass, val, isa);
        ++vector_groups;
        for (unsigned digit = 0; digit < kDigitLanes; ++digit) {
            unsigned mass_value = mass[digit];
            unsigned value_term = (signed_mode != 0) ? 0 : val[digit];
            if ((mass_value == 0U) && (value_term == 0U)) {
                continue;
            }
            auto step = table[offset + digit];
            U id =
                state_key(tr[(carry_class * kDigitLanes) + digit], step.br,
                          step.qp, step.up,
                          static_cast<unsigned int>(
                              int(bd[digit_index]) - int(digit) - int(ub) < 0),
                          (phase + (power * digit)) % unsigned(np));
            auto it = next.find(id);
            if (it == next.end()) {
                budget.reserve(1);
                next.emplace(id, uint16_t(mass_value | (value_term << 3U)));
            } else {
                it->second = uint16_t(
                    (((static_cast<unsigned>(it->second) & kResidueMask) +
                      mass_value) &
                     kResidueMask) |
                    ((((static_cast<unsigned>(it->second) >> 3U) + value_term) &
                      kResidueMask)
                     << 3U));
            }
        }
    }
}
struct TableInput {
    Budget &budget;
    const uint8_t *jd;
    Py_ssize_t digit_index;
    unsigned jp;
    int sigma;
};
void fill_digit_table(std::array<BinStep, kDigitTableSize> &table,
                      TableInput input) {
    auto &[budget, jd, digit_index, jp, sigma] = input;
    budget.tick(kDigitTableSize);

    for (unsigned br = 0; br < 2; ++br) {
        for (unsigned qp = 0; qp < 4; ++qp) {
            for (unsigned up = 0; up < 4; ++up) {
                for (unsigned digit = 0; digit < kDigitLanes; ++digit) {
                    table[((((((br * 4) + qp) * 4) + up) * kDigitLanes) +
                           digit)] = bin_step({
                        jd[digit_index],
                        jp,
                        br,
                        qp,
                        up,
                        digit,
                        digit_index == 0,
                        sigma,
                    });
                }
            }
        }
    }
}
struct DigitValidation {
    const uint8_t *tr;
    const uint8_t *em;
    const uint8_t *bd;
    const uint8_t *jd;
    Py_ssize_t nt;
    Py_ssize_t nb;
};
bool validate_digits(DigitValidation input) {
    const auto &[tr, em, bd, jd, nt, nb] = input;
    for (Py_ssize_t index = 0; index < nt; ++index) {
        if (tr[index] >= nt / kDigitLanes || em[index] > kMaxResidue) {
            PyErr_SetString(PyExc_ValueError, "invalid carry transfer");
            return false;
        }
    }
    for (Py_ssize_t index = 0; index < nb; ++index) {
        if (bd[index] > kMaxDigit || jd[index] > kMaxDigit) {
            PyErr_SetString(PyExc_ValueError, "invalid radix digit");
            return false;
        }
    }
    return true;
}
struct FinalContext {
    Budget &budget;
    const HMap &cur;
    const uint8_t *mask;
    unsigned jp;
    int signed_mode;
    U &result;
};
void fold_final(FinalContext input) {
    auto &[budget, cur, mask, jp, signed_mode, result] = input;
    for (const auto &[key, packed_response] : cur) {
        budget.tick();
        if ((((key >> kBorrowShift) & 1U) != 0U) ||
            (((key >> kUpperBorrowShift) & 1U) != 0U) ||
            (mask[key >> kPhaseShift] == 0U)) {
            continue;
        }
        result =
            (result +
             (U(mask[key >> kPhaseShift]) *
              ((signed_mode != 0) ? (unsigned(packed_response) & kResidueMask)
                                  : (unsigned(packed_response) >> 3U)) *
              bin_flush((key >> kQpShift) & 3U, jp, (key >> kUpShift) & 3U))) &
            kResidueMask;
    }
}
PyObject *hermite_band_packet(PyObject * /*unused*/, PyObject *args) {
    const char *tr0;
    const char *em0;
    const char *bd0;
    const char *jd0;
    const char *mask0;
    Py_ssize_t nt;
    Py_ssize_t ne;
    Py_ssize_t nb;
    Py_ssize_t nj;
    Py_ssize_t np;
    int tail;
    int sigma;
    int signed_mode;
    int portable;
    U work;
    U states;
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
    if (nt < kDigitLanes || nt > Py_ssize_t{kMaxCarryClasses} * kDigitLanes ||
        ((nt % kDigitLanes) != 0) || ne != nt || nb < 1 || nb != nj || np < 1 ||
        np > kMaxPhases || tail < 0 || tail > kMaxResidue ||
        (sigma != 1 && sigma != -1) || states > kMaxStates) {
        PyErr_SetString(PyExc_ValueError, "invalid Hermite band packet");
        return nullptr;
    }
    if (!validate_digits({tr, em, bd, jd, nt, nb})) {
        return nullptr;
    }
    Budget budget(BudgetLimits{work, states, 0}, 0);
    Status status = OK;
    U result = 0;
    U transitions = 0;
    U layers = 0;
    U vector_groups = 0;
    int isa = wordram_isa(portable != 0);
    try {
        // Two sparse frontiers retain semantic residual states only.
        HMap cur;
        HMap next;
        budget.reserve(1);
        const auto tail_bits = static_cast<unsigned>(tail);
        uint16_t initial = static_cast<uint16_t>(1U | (tail_bits << 3U));
        if (signed_mode != 0) {
            initial = (tail_bits & 1U) != 0U ? kResidueMask : 1U;
        }
        cur.emplace(0, initial);
        unsigned jp = 0;
        unsigned power = 1 % unsigned(np);
        for (Py_ssize_t digit_index = 0; digit_index < nb; ++digit_index) {
            // Build the bounded arithmetic digit transfer once per demand
            // digit, not once per carry/phase state.
            std::array<BinStep, kDigitTableSize> table;
            fill_digit_table(table, {budget, jd, digit_index, jp, sigma});
            transfer_frontier({
                budget,
                transitions,
                vector_groups,
                cur,
                next,
                table,
                tr,
                em,
                bd,
                digit_index,
                np,
                power,
                signed_mode,
                isa,
            });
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
            power = power * kDigitLanes % unsigned(np);
            ++layers;
            if (cur.empty()) {
                break;
            }
        }
        fold_final({budget, cur, mask, jp, signed_mode, result});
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
