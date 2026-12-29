// Exact wheel-210 Dirichlet-log count, with a request-owned arithmetic profile.
// No prime labels or rank history are retained by the balanced path.
#ifndef PY_SSIZE_T_CLEAN
#define PY_SSIZE_T_CLEAN
#endif
#include "../native_common/module_init.h"
#include <Python.h>
#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <map>
#include <memory>
#include <new>
#include <numeric>
#include <vector>

#include "hex_window.hpp"
#include "phase_lane.hpp"
#include "prime_context.hpp"
#include "wordram_band.hpp"

#include "balanced_detail.hpp"

namespace {

U balanced(Session &session, U lower_cut, U upper_cut, Budget &budget) {
    // The closed-right interval counts (lower_cut, upper_cut].
    if (lower_cut == upper_cut) {
        return 0;
    }
    if (budget.stage_limit < 4) {
        throw Refusal{STAGES};
    }
    budget.tick();
    if (upper_cut < smallest_uncovered_prime) {
        return Wheel::fixed(upper_cut) - Wheel::fixed(lower_cut);
    }
    if (wheel.canon(lower_cut) == wheel.canon(upper_cut)) {
        return Wheel::fixed(upper_cut) - Wheel::fixed(lower_cut);
    }
    int degree = 0;
    U scale = 1;
    V minprod{};
    minprod[0] = 1;
    while (minprod[static_cast<std::size_t>(degree)] <=
           upper_cut / smallest_uncovered_prime) {
        if (degree + 1 >= coefficient_slots) {
            throw Refusal{INVALID};
        }
        ++degree;
        minprod[static_cast<std::size_t>(degree)] =
            minprod[static_cast<std::size_t>(degree - 1)] *
            smallest_uncovered_prime;
        scale = std::lcm(scale, U(degree));
    }
    if (scale > UINT64_MAX / upper_cut) {
        throw Refusal{INVALID};
    }
    session.profile.ensure(upper_cut, budget);
    const auto &pref = session.profile.pref;
    U cap = session.profile.cap;
    std::map<U, V, std::greater<U>> frontier;
    U acc = 0;
    BalancedFrontier merge{budget, minprod, frontier};
    seed_balanced_frontier(
        {lower_cut, upper_cut, scale, degree, minprod, budget, merge});
    BalancedDrain drain{
        session, budget, merge, pref, minprod, frontier, acc, cap, degree,
    };
    drain.run();
    if (((acc % scale) != 0U) || acc > scale * (upper_cut - lower_cut)) {
        throw Refusal{INVALID};
    }
    U result =
        (acc / scale) + Wheel::fixed(upper_cut) - Wheel::fixed(lower_cut);
    if (result > upper_cut - lower_cut) {
        throw Refusal{INVALID};
    }
    return result;
}

// The narrow hybrid is explicitly a segmented sieve, NOT a basis-free
// quotient. Its scratch is charged separately, and no slots are retained.
struct CutInterval {
    U lower_cut;
    U upper_cut;
};
struct SieveBasis {
    std::unique_ptr<U[]> primes;
    U count = 0;
    U capacity = 0;
};
SieveBasis build_sieve_basis(U root_bound, std::vector<uint8_t> &basis,
                             Budget &budget) {
    SieveBasis result;
    auto &primes = result.primes;
    auto &prime_count = result.count;
    auto &capacity = result.capacity;
    for (U prime = 2; prime <= root_bound; ++prime) {
        budget.tick();
        if (basis[prime] == 0U) {
            continue;
        }
        if (prime_count >= budget.stage_limit) {
            throw Refusal{STAGES};
        }
        if (prime_count == capacity) {
            U next = std::min(budget.stage_limit, std::max<U>(1, 2 * capacity));
            budget.reserve(next);
            budget.tick(next + prime_count);
            auto grown = std::make_unique<U[]>(next);
            if (prime_count != 0U) {
                std::copy_n(primes.get(), prime_count, grown.get());
            }
            primes.swap(grown);
            grown.reset();
            budget.release(capacity);
            capacity = next;
        }
        budget.tick();
        primes[prime_count++] = prime;
        ++budget.s.basis_primes;
        if (prime <= root_bound / prime) {
            U count = ((root_bound - (prime * prime)) / prime) + 1;
            budget.tick(count);
            budget.s.marks += count;
            for (U composite = prime * prime; composite <= root_bound;
                 composite += prime) {
                basis[composite] = 0;
            }
        }
    }
    return result;
}
U narrow(CutInterval interval, Budget &budget) {
    const auto [lower_cut, upper_cut] = interval;
    U root_bound = root2(upper_cut);
    U size = root_bound + 1;
    budget.reserve(size);
    budget.tick(size);
    budget.s.basis_slots += size;
    std::vector<uint8_t> basis(size, 1);
    basis[0] = 0;
    if (root_bound != 0U) {
        basis[1] = 0;
    }
    auto prime_basis = build_sieve_basis(root_bound, basis, budget);
    U total = 0;
    for (U segment_lower = lower_cut + 1; segment_lower <= upper_cut;) {
        U segment_upper =
            std::min(upper_cut, segment_lower + sieve_segment_last_offset);
        U segment_width = segment_upper - segment_lower + 1;
        budget.reserve(segment_width);
        budget.tick(segment_width);
        budget.s.candidates += segment_width;
        std::vector<uint8_t> candidates(segment_width, 1);
        if (segment_lower == 1) {
            candidates[0] = 0;
        }
        for (U prime_index = 0; prime_index < prime_basis.count;
             ++prime_index) {
            U prime = prime_basis.primes[prime_index];
            budget.tick();
            if (prime > segment_upper / prime) {
                break;
            }
            U first_multiple = std::max(
                prime * prime, ((segment_lower + prime - 1) / prime) * prime);
            if (first_multiple > segment_upper) {
                continue;
            }
            U count = ((segment_upper - first_multiple) / prime) + 1;
            budget.tick(count);
            budget.s.marks += count;
            for (U composite = first_multiple; composite <= segment_upper;
                 composite += prime) {
                candidates[composite - segment_lower] = 0;
            }
        }
        budget.tick(segment_width);
        for (auto is_prime : candidates) {
            total += is_prime;
        }
        budget.release(segment_width);
        if (segment_upper == upper_cut) {
            break;
        }
        segment_lower = segment_upper + 1;
    }
    budget.release(size + prime_basis.capacity);
    return total;
}

void destroy(PyObject *capsule) {
    delete static_cast<Session *>(PyCapsule_GetPointer(capsule, CAPSULE));
}
PyObject *create(PyObject * /*module*/, PyObject *args) {
    int mode = 0;
    unsigned long long capacity = 0;
    if (PyArg_ParseTuple(args, "|iK", &mode, &capacity) == 0) {
        return nullptr;
    }
    if (mode < 0 || mode > 2 ||
        ((mode != 0) && (capacity < 2 || capacity > maximum_cache_capacity ||
                         ((capacity & (capacity - 1)) != 0U))) ||
        ((mode == 0) && (capacity != 0U))) {
        PyErr_SetString(PyExc_ValueError,
                        "invalid terminal cache configuration");
        return nullptr;
    }
    try {
        auto *session = new Session;
        session->terminals.mode = mode;
        session->terminals.capacity = capacity;
        auto *capsule = PyCapsule_New(session, CAPSULE, destroy);
        if (capsule == nullptr) {
            delete session;
        }
        return capsule;
    } catch (const std::bad_alloc &) {
        return PyErr_NoMemory();
    }
}
PyObject *count(PyObject * /*module*/, PyObject *args) {
    PyObject *capsule;
    unsigned long long lower_cut;
    unsigned long long upper_cut;
    unsigned long long work_limit;
    unsigned long long state_limit;
    unsigned long long stage_limit;
    int hybrid;
    if (PyArg_ParseTuple(args, "OKKKKKp", &capsule, &lower_cut, &upper_cut,
                         &work_limit, &state_limit, &stage_limit,
                         &hybrid) == 0) {
        return nullptr;
    }
    auto *session =
        static_cast<Session *>(PyCapsule_GetPointer(capsule, CAPSULE));
    if (session == nullptr) {
        return nullptr;
    }
    Budget budget(BudgetLimits{work_limit, state_limit, stage_limit},
                  session->rows());
    budget.optional_owner = &session->terminals;
    budget.reclaim = TerminalCache::discard;
    Status status = OK;
    U result = 0;
    bool segment = (hybrid != 0) && upper_cut >= lower_cut &&
                   upper_cut - lower_cut <=
                       hybrid_width_factor * std::max<U>(1, root2(upper_cut));
    try {
        if (lower_cut > upper_cut || upper_cut > LIMIT ||
            state_limit > maximum_state_limit || budget.live > state_limit) {
            throw Refusal{INVALID};
        }
        result = segment ? narrow({lower_cut, upper_cut}, budget)
                         : balanced(*session, lower_cut, upper_cut, budget);
    } catch (const Refusal &error) {
        status = error.status;
    } catch (const std::bad_alloc &) {
        status = STATES;
    } catch (...) {
        status = INVALID;
    }
    const auto &metrics = budget.s;
    return Py_BuildValue(
        "(iKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKKi)", int(status), result,
        metrics.work, session->rows(), metrics.peak, metrics.builds,
        metrics.hits, metrics.products, metrics.visits, metrics.contractions,
        metrics.expanded, metrics.inserted, metrics.canceled, metrics.pairs,
        metrics.triples, metrics.candidates, metrics.basis_slots,
        metrics.basis_primes, metrics.marks, metrics.pair_probes,
        metrics.triple_probes, metrics.pair_hits, metrics.triple_hits,
        metrics.pair_misses, metrics.triple_misses, metrics.cache_writes,
        metrics.cache_replacements, metrics.shared_pair_probes,
        metrics.residual_probes, metrics.partial_hits, metrics.cache_discards,
        session->terminals.rows(), int(segment));
}
// One already-authenticated physical multiplier and its current histogram.
// The caller charges the complete row before this bounded stack-only action.
void apply_hex_histogram(U multiplier, const V &input, V &output) {
    U carry = 0;
    for (int index = coefficient_slots - 1; index >= 1; --index) {
        U remaining = input[static_cast<std::size_t>(index)];
        int digit = index;
        if (index == 1) {
            digit = swapped_hex_digit;
        } else if (index == swapped_hex_digit) {
            digit = 1;
        }
        U weighted = multiplier * static_cast<U>(digit);
        while (remaining != 0U) {
            U value = weighted + carry;
            U next = value / coefficient_slots;
            auto emitted = static_cast<std::size_t>(value % coefficient_slots);
            if (next == carry) {
                output[emitted] += remaining;
                break;
            }
            ++output[emitted];
            --remaining;
            carry = next;
        }
    }
    while (carry != 0U) {
        ++output[static_cast<std::size_t>(carry % coefficient_slots)];
        carry /= coefficient_slots;
    }
}
PyObject *hex_histogram(PyObject * /*module*/, PyObject *args) {
    PyObject *factor;
    PyObject *hist;
    if (PyArg_ParseTuple(args, "OO", &factor, &hist) == 0) {
        return nullptr;
    }
    if (!PyLong_CheckExact(factor) || !PyTuple_CheckExact(hist) ||
        PyTuple_GET_SIZE(hist) != coefficient_slots) {
        PyErr_SetString(PyExc_ValueError,
                        "invalid hexadecimal histogram packet");
        return nullptr;
    }
    U multiplier = PyLong_AsUnsignedLongLong(factor);
    if (PyErr_Occurred() != nullptr) {
        return nullptr;
    }
    if (multiplier < 1 || multiplier > maximum_hex_multiplier) {
        PyErr_SetString(PyExc_ValueError, "unsupported hexadecimal multiplier");
        return nullptr;
    }
    V input{};
    V output{};
    U total = 0;
    for (Py_ssize_t index = 0; index < coefficient_slots; ++index) {
        PyObject *item = PyTuple_GET_ITEM(hist, index);
        if (!PyLong_CheckExact(item)) {
            PyErr_SetString(PyExc_ValueError, "invalid hexadecimal histogram");
            return nullptr;
        }
        U count = PyLong_AsUnsignedLongLong(item);
        if (PyErr_Occurred() != nullptr) {
            return nullptr;
        }
        if (count > (1ULL << hex_width_bits) - total) {
            PyErr_SetString(PyExc_ValueError, "unsupported hexadecimal width");
            return nullptr;
        }
        input[static_cast<std::size_t>(index)] = count;
        total += count;
    }
    apply_hex_histogram(multiplier, input, output);
    PyObject *result = PyTuple_New(coefficient_slots);
    if (result == nullptr) {
        return nullptr;
    }
    for (Py_ssize_t index = 0; index < coefficient_slots; ++index) {
        PyObject *item = PyLong_FromUnsignedLongLong(
            output[static_cast<std::size_t>(index)]);
        if (item == nullptr) {
            Py_DECREF(result);
            return nullptr;
        }
        PyTuple_SET_ITEM(result, index, item);
    }
    return result;
}
PyMethodDef methods[] = {
    {
        "phase_lane_batch",
        phase_lane::batch,
        METH_VARARGS,
        "Bounded consecutive phase lane.",
    },
    {"create", create, METH_VARARGS, "Create a request-owned profile."},
    {
        "count",
        count,
        METH_VARARGS,
        "Bounded exact closed-right interval count.",
    },
    {
        "wheel_band",
        wheel_band_packet,
        METH_VARARGS,
        "Whole bounded reciprocal wheel band.",
    },
    {
        "hermite_band",
        hermite_band_packet,
        METH_VARARGS,
        "Selected carry-Hermite band contraction.",
    },
    {
        "hex_histogram",
        hex_histogram,
        METH_VARARGS,
        "One bounded swapped hexadecimal histogram.",
    },
    {
        "hex_window",
        hex_window::packet,
        METH_VARARGS,
        "Finite guarded hexadecimal carry window.",
    },
    {nullptr, nullptr, 0, nullptr},
};
PyModuleDef module = {
    PyModuleDef_HEAD_INIT,
    "_prime_count",
    nullptr,
    -1,
    methods,
    nullptr,
    nullptr,
    nullptr,
    nullptr,
};
} // namespace
extern "C" PyObject *number_compiler_prime_module_create() {
    return PyModule_Create(&module);
}
