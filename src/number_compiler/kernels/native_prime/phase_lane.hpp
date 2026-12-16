#ifndef NUMBER_COMPILER_NATIVE_PRIME_PHASE_LANE_HPP
#define NUMBER_COMPILER_NATIVE_PRIME_PHASE_LANE_HPP

#include <Python.h>
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <new>
#include <vector>

namespace phase_lane {
using U = unsigned long long;
constexpr U MAX_VALUE = 65536ULL;
constexpr U MAX_CANDIDATES = 1024;

inline U root_of(U n) {
    U r = static_cast<U>(std::sqrt(static_cast<long double>(n)));
    while ((r + 1) <= n / (r + 1))
        ++r;
    while (r && r > n / r)
        --r;
    return r;
}
inline bool within_square(U n, U p) { return p >= 256 || n <= p * p; }

inline unsigned bits(U n) {
    unsigned count = 0;
    while (n != 0) {
        ++count;
        n >>= 1;
    }
    return count;
}

// Independently builds the divisor basis and the least odd divisor of each
// segment cell. The caller retains authority for its consecutive source prefix.
inline PyObject *batch(PyObject *, PyObject *args) {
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
    if (PyErr_Occurred())
        return nullptr;
    if (previous < 2 || previous > MAX_VALUE || ceiling > MAX_VALUE ||
        requested == 0 || requested > 64 || limit == 0 ||
        limit > MAX_CANDIDATES || (previous != 2 && (previous & 1) == 0)) {
        PyErr_SetString(PyExc_ValueError,
                        "unsupported prime phase-lane bounds");
        return nullptr;
    }
    try {
        U current = previous, seen = 0, work = 0, bit_work = 0;
        U start = previous == 2 ? 3 : previous + 2;
        U end = std::min(ceiling, start + 2 * (limit - 1));
        U root = root_of(end);
        std::vector<std::uint8_t> sieve(root + 1, 1);
        std::vector<std::uint32_t> primes;
        std::vector<U> bit_prefix(1, 0);
        primes.reserve(root);
        bit_prefix.reserve(root + 1);
        for (U p = 2; p <= root; ++p) {
            if (!sieve[p])
                continue;
            if (p != 2) {
                primes.push_back(static_cast<std::uint32_t>(p));
                bit_prefix.push_back(bit_prefix.back() + bits(p));
            }
            if (p <= root / p)
                for (U j = p * p; j <= root; j += p)
                    sieve[j] = 0;
        }
        std::size_t count =
            start <= end ? static_cast<std::size_t>((end - start) / 2 + 1) : 0;
        std::vector<std::uint32_t> least(count, 0);
        for (auto p : primes) {
            U first = std::max<U>(U(p) * p, ((start + p - 1) / p) * p);
            if ((first & 1) == 0)
                first += p;
            for (U n = first; n <= end; n += 2 * U(p)) {
                auto &slot = least[static_cast<std::size_t>((n - start) / 2)];
                if (slot == 0)
                    slot = p;
            }
        }
        PyObject *events = PyList_New(0);
        if (!events)
            return nullptr;
        U examined = 0;
        for (std::size_t i = 0; i < count; ++i) {
            U n = start + 2 * i;
            if (!within_square(n, current))
                break;
            const U bound = least[i] ? least[i] : root_of(n);
            const auto trials = static_cast<U>(
                std::upper_bound(primes.begin(), primes.end(), bound) -
                primes.begin());
            ++examined;
            ++seen;
            work += 1 + trials;
            bit_work += U(bits(n)) * (1 + trials) + bit_prefix[trials];
            if (least[i])
                continue;
            PyObject *entry = Py_BuildValue("(KKKK)", n, seen, work, bit_work);
            if (!entry || PyList_Append(events, entry) < 0) {
                Py_XDECREF(entry);
                Py_DECREF(events);
                return nullptr;
            }
            Py_DECREF(entry);
            current = n;
            seen = work = bit_work = 0;
            if (static_cast<U>(PyList_GET_SIZE(events)) == requested)
                break;
        }
        // If the last odd <= ceiling was reached, no continuation is required.
        U next = start + 2 * examined;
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
