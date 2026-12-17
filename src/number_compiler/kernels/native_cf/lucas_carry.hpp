#ifndef NUMBER_COMPILER_CF_LUCAS_CARRY_HPP
#define NUMBER_COMPILER_CF_LUCAS_CARRY_HPP

#include "../native_common/hash_mix.hpp"
#include <Python.h>
#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <limits>
#include <new>
#include <stdexcept>
#include <unordered_map>
#include <utility>

#ifdef __SIZEOF_INT128__
namespace number_compiler::cf_lucas {
// Port of the Pow5 donor's live arithmetic carry key and six-port
// point-pair coefficient contraction. No phase paths are retained.
using U = std::uint64_t;
using Wide = __uint128_t;
using Key = std::array<Wide, 2>;
using Value = std::array<U, 6>;

struct KeyHash {
    std::size_t operator()(const Key &key) const noexcept {
        U hash_value = 0;
        for (Wide element : key) {
            hash_value = native::mix64(hash_value ^ U(element));
            hash_value = native::mix64(hash_value ^ U(element >> 64U));
        }
        return hash_value;
    }
};
using Table = std::unordered_map<Key, Value, KeyHash>;

constexpr unsigned point(unsigned digit, unsigned port) {
    constexpr std::array<unsigned, 5> inverse{0, 1, 3, 2, 4};
    if (port == 5) {
        return (digit + 1) % 5;
    }
    return port == 0 ? 5 : (digit + 1 + inverse[port]) % 5;
}
struct Digits {
    std::array<std::array<unsigned, 6>, 5> ports{};
    std::array<std::array<U, 64>, 5> columns{};
    constexpr Digits() {
        for (unsigned digit = 0; digit < 5; ++digit) {
            for (unsigned index = 0; index < 6; ++index) {
                ports[digit][index] = point(digit, index);
            }
            for (unsigned mask = 0; mask < 64; ++mask) {
                for (unsigned index = 0; index < 6; ++index) {
                    columns[digit][mask] |= U((mask >> index) & 1U)
                                            << ports[digit][index];
                }
            }
        }
    }
};
inline constexpr Digits digits{};
inline U move(U value, unsigned left_digit, unsigned right_digit) {
    U out = 0;
    for (unsigned index = 0; index < 6; ++index) {
        out |= digits.columns[right_digit][(value >> (6 * index)) & 63U]
               << (6 * digits.ports[left_digit][index]);
    }
    return out;
}
inline unsigned bits(Wide value) {
    U hi = U(value >> 64U), lo = U(value);
    return (hi != 0U) ? 64U + unsigned(std::bit_width(hi))
                      : unsigned(std::bit_width(lo));
}
inline U word(PyObject *value) {
    if (!PyLong_CheckExact(value)) {
        throw std::invalid_argument("nonintegral Lucas word");
    }
    U result = PyLong_AsUnsignedLongLong(value);
    if (PyErr_Occurred() != nullptr) {
        throw std::invalid_argument("Lucas word overflow");
    }
    return result;
}
inline Wide wide(PyObject *pair) {
    if (!PyTuple_CheckExact(pair) || PyTuple_GET_SIZE(pair) != 2) {
        throw std::invalid_argument("invalid Lucas limb pair");
    }
    return Wide(word(PyTuple_GET_ITEM(pair, 0))) |
           (Wide(word(PyTuple_GET_ITEM(pair, 1))) << 64U);
}
struct Budget : std::exception {
}; // no partial coefficient is returned on refusal
struct Work {
    U limit, cap, used = 0, peak = 0, stages = 0, separator_joins = 0;
    void charge(U cost) {
        if (cost > limit - used) {
            throw Budget{};
        }
        used += cost;
    }
};

// The same cut law drives parity, exact integer counts and joint support.
struct Cut {
    unsigned remaining, chains, divisor, limbs = 0;
    bool close, shared;
    Key next{}, shifts{}, moduli{};
    Cut(unsigned remaining_bits, unsigned columns, bool joint,
        const Key &powers, const Key &multipliers)
        : remaining(remaining_bits), chains(joint ? 1 : 2),
          divisor(remaining_bits <= columns ? 10 : 2),
          close(remaining_bits <= columns), shared(joint) {
        for (unsigned slot = 0; slot < chains; ++slot) {
            next[slot] = close ? powers[slot] / 5 : powers[slot];
            shifts[slot] = powers[slot] *
                           (multipliers[slot] & ((Wide(1) << remaining) - 1));
            moduli[slot] = next[slot] << (remaining - 1);
            limbs +=
                (std::max(bits(powers[slot]) + remaining, bits(shifts[slot])) +
                 63) /
                64;
        }
    }
    Key step(const Key &key, unsigned input_bit, unsigned &left_digit,
             unsigned &right_digit) const {
        Key child{}, quotient{};
        std::array<unsigned, 2> residue{};
        for (unsigned slot = 0; slot < chains; ++slot) {
            Wide shifted = key[slot] + ((input_bit != 0U) ? shifts[slot] : 0);
            quotient[slot] = shifted / divisor;
            residue[slot] = unsigned(shifted % divisor);
            if (remaining > 1) {
                child[slot] = quotient[slot] % moduli[slot];
            }
        }
        if (close) {
            left_digit = shared ? unsigned(quotient[0] % 5) : residue[0] / 2;
            right_digit = shared ? residue[0] / 2 : residue[1] / 2;
        }
        return child;
    }
};
// A projective permutation is uniquely determined by the images of 0,1,2.
// Close the finite projective action generated by the digit letters, then
// precompute its relative transport a E b^-1. No physical phase is a key.
using Perm = std::array<unsigned, 6>;
constexpr unsigned perm_key(const Perm &permutation) {
    return (36 * permutation[0]) + (6 * permutation[1]) + permutation[2];
}
constexpr Perm identity_perm{0, 1, 2, 3, 4, 5};
constexpr unsigned identity_key = perm_key(identity_perm);
struct Relative {
    std::array<Perm, 216> perms{};
    std::array<bool, 216> seen{};
    std::array<std::array<std::array<unsigned, 216>, 5>, 5> image{};
    constexpr Relative() {
        std::array<unsigned, 216> queue{};
        unsigned size = 1;
        queue[0] = identity_key;
        perms[identity_key] = identity_perm;
        seen[identity_key] = true;
        for (unsigned index = 0; index < size; ++index) {
            for (unsigned left_digit = 0; left_digit < 5; ++left_digit) {
                Perm permutation{};
                for (unsigned slot = 0; slot < 6; ++slot) {
                    permutation[slot] =
                        digits.ports[left_digit][perms[queue[index]][slot]];
                }
                unsigned code = perm_key(permutation);
                if (!seen[code]) {
                    seen[code] = true;
                    perms[code] = permutation;
                    queue[size++] = code;
                }
            }
        }
        for (unsigned left_digit = 0; left_digit < 5; ++left_digit) {
            for (unsigned right_digit = 0; right_digit < 5; ++right_digit) {
                Perm inv{};
                for (unsigned slot = 0; slot < 6; ++slot) {
                    inv[digits.ports[right_digit][slot]] = slot;
                }
                for (unsigned index = 0; index < size; ++index) {
                    unsigned code = queue[index];
                    Perm permutation{};
                    for (unsigned slot = 0; slot < 6; ++slot) {
                        permutation[slot] =
                            digits.ports[left_digit][perms[code][inv[slot]]];
                    }
                    image[left_digit][right_digit][code] =
                        perm_key(permutation);
                }
            }
        }
    }
};
inline constexpr Relative relative{};
struct CountKey {
    Key carry;
    unsigned point;
    bool operator==(const CountKey &) const = default;
};
struct CountHash {
    std::size_t operator()(const CountKey &key) const noexcept {
        return native::mix64(KeyHash{}(key.carry) ^ key.point);
    }
};
using CountTable = std::unordered_map<CountKey, U, CountHash>;
inline void add_count(U &total, U increment) {
    if (increment > std::numeric_limits<U>::max() - total) {
        throw std::overflow_error("Lucas count overflow");
    }
    total += increment;
}
} // namespace number_compiler::cf_lucas

#include "lucas_separator.hpp"

namespace number_compiler::cf_lucas {
inline U run_count(CountTable states, unsigned depth, unsigned columns, U free,
                   U fixed, bool shared, bool any, Key powers,
                   const Key &multipliers, Work &work) {
    U result = 0;
    work.peak = states.size();
    for (unsigned index = 0; index < depth && !states.empty(); ++index) {
#ifdef NC_CF_VECTOR_SEPARATOR
        if (depth - index == 9 && columns >= 9 && shared && !any &&
            (free >> index) == 63 && ((fixed >> index) == 0U) &&
            (multipliers[0] & 511U) == 1 && powers[0] == Wide(base5) * base5 &&
            use_separator(states, work)) {
            return contract_separator(states, work);
        }
#endif
        Cut cut(depth - index, columns, shared, powers, multipliers);
        work.charge(cut.limbs);
        unsigned first = (((free >> index) & 1U) != 0U)
                             ? 0
                             : unsigned((fixed >> index) & 1U),
                 last = (((free >> index) & 1U) != 0U) ? 1 : first;
        CountTable following;
        if (cut.remaining > 1) {
            following.reserve(
                std::min<U>(work.cap, states.size() * (last - first + 1)));
        }
        for (const auto &entry : states) {
            for (unsigned input_bit = first; input_bit <= last; ++input_bit) {
                work.charge(3 + cut.limbs + (cut.close ? 1 : 0));
                unsigned left_digit = 0, right_digit = 0,
                         port = entry.first.point;
                Key child = cut.step(entry.first.carry, input_bit, left_digit,
                                     right_digit);
                if (cut.close) {
                    port = any ? relative.image[left_digit][right_digit][port]
                               : (6 * digits.ports[left_digit][port / 6]) +
                                     digits.ports[right_digit][port % 6];
                }
                if (cut.remaining == 1) {
                    if (any ? port != identity_key : port / 6 != port % 6) {
                        add_count(result, entry.second);
                    }
                    continue;
                }
                CountKey key{child, port};
                auto found = following.find(key);
                if (found != following.end()) {
                    work.charge(1);
                    add_count(found->second, entry.second);
                } else {
                    if (following.size() >= work.cap) {
                        throw Budget{};
                    }
                    following.emplace(key, entry.second);
                    work.peak = std::max<U>(work.peak, following.size());
                }
            }
        }
        states.swap(following);
        powers = cut.next;
        ++work.stages;
    }
    return result;
}

inline PyObject *carry_receiver(PyObject *args, bool integer,
                                bool stream = false) {

    unsigned depth, columns;
    unsigned long long free, fixed, limit, capacity;
    int shared;
    PyObject *seed_arg, *power_arg, *mul_arg, *mode_arg;
    if (PyArg_ParseTuple(args, "IIKKpOOOOKK", &depth, &columns, &free, &fixed,
                         &shared, &seed_arg, &power_arg, &mul_arg, &mode_arg,
                         &limit, &capacity) == 0) {
        return nullptr;
    }
    Work work{limit, capacity};
    try {
        const unsigned chains = (shared != 0) ? 1 : 2;
        if ((depth == 0U) || depth > 64 || (columns == 0U) || columns > depth ||
            ((free & fixed) != 0U) ||
            (depth < 64 && (((free | fixed) >> depth) != 0U)) ||
            (limit == 0U) || limit > 1000000 || (capacity == 0U) ||
            capacity > 1000000 || !PyTuple_CheckExact(seed_arg) ||
            !PyTuple_CheckExact(power_arg) || !PyTuple_CheckExact(mul_arg) ||
            !PyTuple_CheckExact(mode_arg) ||
            PyTuple_GET_SIZE(power_arg) != chains ||
            PyTuple_GET_SIZE(mul_arg) != chains) {
            throw std::invalid_argument("invalid native Lucas aperture");
        }
        const auto channels = std::size_t(PyTuple_GET_SIZE(seed_arg));
        if (integer ? channels > 1 : (channels != 1 && channels != 6)) {
            throw std::invalid_argument("invalid Lucas covector arity");
        }
        Value seed{};
        unsigned seed_point = identity_key;
        for (std::size_t index = 0; index < channels; ++index) {
            U port = word(PyTuple_GET_ITEM(seed_arg, Py_ssize_t(index)));
            if (port >= 6) {
                throw std::invalid_argument("invalid Lucas point");
            }
            seed[index] = U(1) << (7 * port);
            seed_point = 7 * unsigned(port);
        }
        Key powers{}, multipliers{};
        Wide expected = 1;
        for (unsigned index = 0; index < columns + unsigned(shared); ++index) {
            if (bits(expected) > 123) {
                throw std::invalid_argument("Lucas carry span overflow");
            }
            expected *= 5;
        }
        for (unsigned index = 0; index < chains; ++index) {
            powers[index] = wide(PyTuple_GET_ITEM(power_arg, index));
            multipliers[index] = wide(PyTuple_GET_ITEM(mul_arg, index));
            if (powers[index] != expected || bits(expected) + depth > 126 ||
                ((multipliers[index] & 1U) == 0U) ||
                multipliers[index] >= (Wide(1) << depth)) {
                throw std::invalid_argument("invalid native Lucas transport");
            }
        }
        if (stream && PyTuple_GET_SIZE(mode_arg) != 1) {
            throw std::invalid_argument("stream requires one initial mode");
        }
        if (U(PyTuple_GET_SIZE(mode_arg)) > work.cap) {
            throw Budget{};
        }
        Table states;
        CountTable count_states;
        if (integer) {
            count_states.reserve(std::size_t(PyTuple_GET_SIZE(mode_arg)));
        } else {
            states.reserve(std::size_t(PyTuple_GET_SIZE(mode_arg)));
        }
        U mass = 0;
        for (Py_ssize_t index = 0; index < PyTuple_GET_SIZE(mode_arg);
             ++index) {
            auto *row = PyTuple_GET_ITEM(mode_arg, index);
            U weight = 1;
            if (integer) {
                if (!PyTuple_CheckExact(row) || PyTuple_GET_SIZE(row) != 2) {
                    throw std::invalid_argument("invalid weighted Lucas mode");
                }
                weight = word(PyTuple_GET_ITEM(row, 1));
                if (weight == 0U) {
                    throw std::invalid_argument("zero initial Lucas mass");
                }
                add_count(mass, weight);
                row = PyTuple_GET_ITEM(row, 0);
            }
            if (!PyTuple_CheckExact(row) || PyTuple_GET_SIZE(row) != chains) {
                throw std::invalid_argument("invalid Lucas mode");
            }
            Key key{};
            for (unsigned slot = 0; slot < chains; ++slot) {
                key[slot] = wide(PyTuple_GET_ITEM(row, slot));
                if (key[slot] >= (powers[slot] << depth)) {
                    throw std::invalid_argument("foreign Lucas mode");
                }
            }
            work.charge(1);
            if (integer) {
                if (!count_states.emplace(CountKey{key, seed_point}, weight)
                         .second) {
                    throw std::invalid_argument("duplicate Lucas mode");
                }
            } else if (!states.emplace(key, seed).second) {
                {
                    throw std::invalid_argument("duplicate Lucas mode");
                }
            }
        }
        if (integer) {
            if (std::popcount(U(free)) >= 64 ||
                mass > (std::numeric_limits<U>::max() >>
                        unsigned(std::popcount(U(free))))) {
                throw std::invalid_argument(
                    "Lucas count mass outside native aperture");
            }
            U result =
#ifdef NC_CF_VECTOR_SEPARATOR
                stream ? stream_count(count_states, depth, columns, free, fixed,
                                      shared != 0, channels == 0, powers,
                                      multipliers, work)
                       :
#endif
                       run_count(std::move(count_states), depth, columns, free,
                                 fixed, shared != 0, channels == 0, powers,
                                 multipliers, work);
            if (work.separator_joins != 0U) {
                return Py_BuildValue("(KKKKOK)", (unsigned long long)result,
                                     (unsigned long long)work.used,
                                     (unsigned long long)work.stages,
                                     (unsigned long long)work.peak, Py_False,
                                     (unsigned long long)work.separator_joins);
            }
            return Py_BuildValue("(KKKKO)", (unsigned long long)result,
                                 (unsigned long long)work.used,
                                 (unsigned long long)work.stages,
                                 (unsigned long long)work.peak, Py_False);
        }
        work.peak = states.size();
        for (unsigned index = 0; index < depth && !states.empty(); ++index) {
            Cut cut(depth - index, columns, shared != 0, powers, multipliers);
            work.charge(cut.limbs);
            unsigned first = (((free >> index) & 1U) != 0U)
                                 ? 0
                                 : unsigned((fixed >> index) & 1U);
            unsigned last = (((free >> index) & 1U) != 0U) ? 1 : first;
            Table following;
            following.reserve(
                std::min<U>(work.cap, states.size() * (last - first + 1)));
            for (const auto &entry : states) {
                for (unsigned input_bit = first; input_bit <= last;
                     ++input_bit) {
                    work.charge(3 + cut.limbs + (cut.close ? U(channels) : 0));
                    unsigned left_digit = 0, right_digit = 0;
                    Key child = cut.step(entry.first, input_bit, left_digit,
                                         right_digit);
                    Value value = entry.second;
                    if (cut.close) {
                        for (std::size_t slot = 0; slot < channels; ++slot) {
                            value[slot] =
                                move(value[slot], left_digit, right_digit);
                        }
                    }
                    auto where = following.find(child);
                    if (where != following.end()) {
                        work.charge(channels);
                        bool nonzero = false;
                        for (std::size_t slot = 0; slot < channels; ++slot) {
                            where->second[slot] ^= value[slot];
                            nonzero |= where->second[slot] != 0;
                        }
                        if (!nonzero) {
                            following.erase(where);
                        }
                    } else {
                        if (following.size() >= work.cap) {
                            throw Budget{};
                        }
                        following.emplace(child, value);
                        work.peak = std::max<U>(work.peak, following.size());
                    }
                }
            }
            states.swap(following);
            powers = cut.next;
            ++work.stages;
        }
        Value sum{};
        U diagonal = 0, result = 0;
        for (const auto &row : states) {
            work.charge(channels);
            for (std::size_t slot = 0; slot < channels; ++slot) {
                sum[slot] ^= row.second[slot];
            }
        }
        for (unsigned slot = 0; slot < 6; ++slot) {
            diagonal |= U(1) << (7 * slot);
        }
        for (std::size_t slot = 0; slot < channels; ++slot) {
            result |= (U(std::popcount(sum[slot] & ~diagonal)) & 1U) << slot;
        }
        return Py_BuildValue("(KKKKO)", (unsigned long long)result,
                             (unsigned long long)work.used,
                             (unsigned long long)work.stages,
                             (unsigned long long)work.peak, Py_False);
    } catch (const Budget &) {
        return Py_BuildValue("(KKKKO)", 0ULL, (unsigned long long)work.used,
                             (unsigned long long)work.stages,
                             (unsigned long long)work.peak, Py_True);
    } catch (const std::bad_alloc &) {
        return PyErr_NoMemory();
    } catch (const std::exception &e) {
        if (PyErr_Occurred() == nullptr) {
            PyErr_SetString(PyExc_ValueError, e.what());
        }
        return nullptr;
    }
}
#ifdef NC_CF_VECTOR_SEPARATOR
inline PyObject *carry_stream(PyObject * /*unused*/, PyObject *args) {
    return carry_receiver(args, true, true);
}
#endif
inline PyObject *carry_parity(PyObject * /*unused*/, PyObject *args) {
    return carry_receiver(args, false);
}
inline PyObject *carry_count(PyObject * /*unused*/, PyObject *args) {
    return carry_receiver(args, true);
}
} // namespace number_compiler::cf_lucas
#endif
#endif
