#ifndef NUMBER_COMPILER_NATIVE_PRIME_PHASE_LANE_HPP
#define NUMBER_COMPILER_NATIVE_PRIME_PHASE_LANE_HPP

#include <Python.h>
#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <new>
#include <vector>

namespace phase_lane {
using U = unsigned long long;
constexpr U MAX_VALUE = 65536ULL;
constexpr U MAX_CANDIDATES = 1024;

inline U root_of(U candidate) {
    U root = static_cast<U>(std::sqrt(static_cast<long double>(candidate)));
    while ((root + 1) <= candidate / (root + 1)) {
        ++root;
    }
    while ((root != 0U) && root > candidate / root) {
        --root;
    }
    return root;
}
inline bool within_square(U candidate, U divisor) {
    return divisor >= 256 || candidate <= divisor * divisor;
}

inline unsigned bits(U candidate) {
    unsigned count = 0;
    while (candidate != 0) {
        ++count;
        candidate >>= 1U;
    }
    return count;
}

// Independently builds the divisor basis and the least odd divisor of each
// segment cell. The caller retains authority for its consecutive source prefix.
inline PyObject *batch(PyObject * /*unused*/, PyObject *args) {
    U previous, ceiling, requested, limit;
    if (!PyTuple_Check(args) || PyTuple_GET_SIZE(args) != 4 ||
        !PyLong_CheckExact(PyTuple_GET_ITEM(args, 0)) ||
        !PyLong_CheckExact(PyTuple_GET_ITEM(args, 1)) ||
        !PyLong_CheckExact(PyTuple_GET_ITEM(args, 2)) ||
        !PyLong_CheckExact(PyTuple_GET_ITEM(args, 3))) {
        PyErr_SetString(PyExc_TypeError,
                        "prime phase-lane arguments must be exact integers");
        return nullptr;
    }
    previous = PyLong_AsUnsignedLongLong(PyTuple_GET_ITEM(args, 0));
    ceiling = PyLong_AsUnsignedLongLong(PyTuple_GET_ITEM(args, 1));
    requested = PyLong_AsUnsignedLongLong(PyTuple_GET_ITEM(args, 2));
    limit = PyLong_AsUnsignedLongLong(PyTuple_GET_ITEM(args, 3));
    if (PyErr_Occurred() != nullptr) {
        return nullptr;
    }
    if (previous < 2 || previous > MAX_VALUE || ceiling > MAX_VALUE ||
        requested == 0 || requested > 64 || limit == 0 ||
        limit > MAX_CANDIDATES || (previous != 2 && (previous & 1ULL) == 0)) {
        PyErr_SetString(PyExc_ValueError,
                        "unsupported prime phase-lane bounds");
        return nullptr;
    }
    try {
        U current = previous, seen = 0, work = 0, bit_work = 0;
        U start = previous == 2 ? 3 : previous + 2;
        U end = std::min(ceiling, start + (2 * (limit - 1)));
        U root = root_of(end);
        std::vector<std::uint8_t> sieve(root + 1, 1);
        std::vector<std::uint32_t> primes;
        std::vector<U> bit_prefix(1, 0);
        primes.reserve(root);
        bit_prefix.reserve(root + 1);
        for (U divisor = 2; divisor <= root; ++divisor) {
            if (sieve[divisor] == 0U) {
                continue;
            }
            if (divisor != 2) {
                primes.push_back(static_cast<std::uint32_t>(divisor));
                bit_prefix.push_back(bit_prefix.back() + bits(divisor));
            }
            if (divisor <= root / divisor) {
                for (U multiple = divisor * divisor; multiple <= root;
                     multiple += divisor) {
                    sieve[multiple] = 0;
                }
            }
        }
        std::size_t count =
            start <= end ? static_cast<std::size_t>(((end - start) / 2) + 1)
                         : 0;
        std::vector<std::uint32_t> least(count, 0);
        for (auto divisor : primes) {
            U first = std::max<U>(static_cast<U>(divisor) * divisor,
                                  ((start + divisor - 1) / divisor) * divisor);
            if ((first & 1ULL) == 0) {
                first += divisor;
            }
            for (U candidate = first; candidate <= end;
                 candidate += 2 * static_cast<U>(divisor)) {
                auto &slot =
                    least[static_cast<std::size_t>((candidate - start) / 2)];
                if (slot == 0) {
                    slot = divisor;
                }
            }
        }
        PyObject *events = PyList_New(0);
        if (events == nullptr) {
            return nullptr;
        }
        U examined = 0;
        for (std::size_t index = 0; index < count; ++index) {
            U candidate = start + (2 * index);
            if (!within_square(candidate, current)) {
                break;
            }
            const U bound =
                (least[index] != 0U) ? least[index] : root_of(candidate);
            const auto trials = static_cast<U>(
                std::upper_bound(primes.begin(), primes.end(), bound) -
                primes.begin());
            ++examined;
            ++seen;
            work += 1 + trials;
            bit_work += (static_cast<U>(bits(candidate)) * (1 + trials)) +
                        bit_prefix[trials];
            if (least[index] != 0U) {
                continue;
            }
            PyObject *entry =
                Py_BuildValue("(KKKK)", candidate, seen, work, bit_work);
            if ((entry == nullptr) || PyList_Append(events, entry) < 0) {
                Py_XDECREF(entry);
                Py_DECREF(events);
                return nullptr;
            }
            Py_DECREF(entry);
            current = candidate;
            seen = work = bit_work = 0;
            if (static_cast<U>(PyList_GET_SIZE(events)) == requested) {
                break;
            }
        }
        // If the last odd <= ceiling was reached, no continuation is required.
        U next = start + (2 * examined);
        bool complete = next > ceiling && within_square(ceiling, current);
        PyObject *result =
            Py_BuildValue("(NKKKO)", events, seen, work, bit_work,
                          complete ? Py_True : Py_False);
        return result;
    } catch (const std::bad_alloc &) {
        return PyErr_NoMemory();
    }
}
} // namespace phase_lane

#endif
