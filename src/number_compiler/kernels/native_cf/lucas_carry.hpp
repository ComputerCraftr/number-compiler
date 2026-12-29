#ifndef NUMBER_COMPILER_CF_LUCAS_CARRY_HPP
#define NUMBER_COMPILER_CF_LUCAS_CARRY_HPP

#include "lucas_domain.hpp"
#include "lucas_separator.hpp"
#include <Python.h>
#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <exception>
#include <limits>
#include <new>
#include <stdexcept>
#include <unordered_map>
#include <utility>

#ifdef __SIZEOF_INT128__

namespace number_compiler::cf_lucas {
constexpr unsigned carry_word_bits = std::numeric_limits<U>::digits;
constexpr unsigned carry_port_stride = port_count + 1U;
constexpr unsigned carry_power_bit_limit = 123U;
constexpr unsigned carry_transport_bit_limit = 126U;
constexpr U carry_max_work = 1000000U;
constexpr U carry_max_capacity = 1000000U;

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
           (Wide(word(PyTuple_GET_ITEM(pair, 1))) << carry_word_bits);
}

struct CarryChart {
    unsigned depth{};
    unsigned columns{};
    U free_bits{};
    U fixed_bits{};
    bool shared{};
    bool any{};
    Key powers{};
    Key multipliers{};
};

struct InputRange {
    unsigned first;
    unsigned last;
};

inline InputRange input_range(const CarryChart &chart, unsigned index) {
    const unsigned first = (((chart.free_bits >> index) & 1U) != 0U)
                               ? 0U
                               : unsigned((chart.fixed_bits >> index) & 1U);
    const unsigned last =
        (((chart.free_bits >> index) & 1U) != 0U) ? 1U : first;
    return {first, last};
}

struct CountTransition {
    const Cut &cut;
    bool any;
    CountTable &following;
    U &result;
    Work &work;
};

inline void count_transition(const CountTable::value_type &entry,
                             unsigned input_bit, const CountTransition &step) {
    step.work.charge(3 + step.cut.limbs + (step.cut.close ? 1 : 0));
    unsigned left_digit = 0;
    unsigned right_digit = 0;
    unsigned point_value = entry.first.point;
    Key child =
        step.cut.step(entry.first.carry, input_bit, {left_digit, right_digit});
    if (step.cut.close) {
        point_value =
            step.any ? relative.image[left_digit][right_digit][point_value]
                     : (port_count *
                        digits.ports[left_digit][point_value / port_count]) +
                           digits.ports[right_digit][point_value % port_count];
    }
    if (step.cut.remaining == 1) {
        if (step.any ? point_value != identity_key
                     : point_value / port_count != point_value % port_count) {
            add_count(step.result, entry.second);
        }
        return;
    }
    CountKey key{child, point_value};
    auto found = step.following.find(key);
    if (found != step.following.end()) {
        step.work.charge(1);
        add_count(found->second, entry.second);
    } else {
        if (step.following.size() >= step.work.cap) {
            throw Budget{};
        }
        step.following.emplace(key, entry.second);
        step.work.peak = std::max<U>(step.work.peak, step.following.size());
    }
}

#ifdef NC_CF_VECTOR_SEPARATOR
inline bool can_contract_separator(const CarryChart &chart, unsigned index,
                                   const CountTable &states, Work &work) {
    constexpr U free_mask = (U{1} << port_count) - 1U;
    constexpr U multiplier_mask = (U{1} << closing_columns) - 1U;
    return chart.depth - index == closing_columns &&
           chart.columns >= closing_columns && chart.shared && !chart.any &&
           (chart.free_bits >> index) == free_mask &&
           ((chart.fixed_bits >> index) == 0U) &&
           (chart.multipliers[0] & multiplier_mask) == 1 &&
           chart.powers[0] == Wide(base5) * base5 &&
           use_separator(states, work);
}
#endif

inline U run_count(CountTable states, CarryChart chart, Work &work) {
    U result = 0;
    work.peak = states.size();
    for (unsigned index = 0; index < chart.depth && !states.empty(); ++index) {
#ifdef NC_CF_VECTOR_SEPARATOR
        if (can_contract_separator(chart, index, states, work)) {
            return contract_separator(states, work);
        }
#endif
        Cut cut(chart.depth - index, chart.columns, chart.shared, chart.powers,
                chart.multipliers);
        work.charge(cut.limbs);
        const auto range = input_range(chart, index);
        CountTable following;
        if (cut.remaining > 1) {
            following.reserve(std::min<U>(
                work.cap, states.size() * (range.last - range.first + 1)));
        }
        const CountTransition step{cut, chart.any, following, result, work};
        for (const auto &entry : states) {
            for (unsigned bit = range.first; bit <= range.last; ++bit) {
                count_transition(entry, bit, step);
            }
        }
        states.swap(following);
        chart.powers = cut.next;
        ++work.stages;
    }
    return result;
}

struct ParityTransition {
    const Cut &cut;
    std::size_t channels;
    Table &following;
    Work &work;
};

inline void parity_transition(const Table::value_type &entry,
                              unsigned input_bit,
                              const ParityTransition &step) {
    step.work.charge(3 + step.cut.limbs +
                     (step.cut.close ? U(step.channels) : 0));
    unsigned left_digit = 0;
    unsigned right_digit = 0;
    Key child =
        step.cut.step(entry.first, input_bit, {left_digit, right_digit});
    Value value = entry.second;
    if (step.cut.close) {
        for (std::size_t slot = 0; slot < step.channels; ++slot) {
            value[slot] = move(value[slot], left_digit, right_digit);
        }
    }
    auto where = step.following.find(child);
    if (where != step.following.end()) {
        step.work.charge(step.channels);
        bool nonzero = false;
        for (std::size_t slot = 0; slot < step.channels; ++slot) {
            where->second[slot] ^= value[slot];
            nonzero |= where->second[slot] != 0;
        }
        if (!nonzero) {
            step.following.erase(where);
        }
    } else {
        if (step.following.size() >= step.work.cap) {
            throw Budget{};
        }
        step.following.emplace(child, value);
        step.work.peak = std::max<U>(step.work.peak, step.following.size());
    }
}

inline U parity_result(const Table &states, std::size_t channels, Work &work) {
    Value sum{};
    U diagonal = 0;
    U result = 0;
    for (const auto &row : states) {
        work.charge(channels);
        for (std::size_t slot = 0; slot < channels; ++slot) {
            sum[slot] ^= row.second[slot];
        }
    }
    for (unsigned slot = 0; slot < port_count; ++slot) {
        diagonal |= U(1) << (carry_port_stride * slot);
    }
    for (std::size_t slot = 0; slot < channels; ++slot) {
        result |= (U(std::popcount(sum[slot] & ~diagonal)) & 1U) << slot;
    }
    return result;
}

inline U run_parity(Table states, CarryChart chart, std::size_t channels,
                    Work &work) {
    work.peak = states.size();
    for (unsigned index = 0; index < chart.depth && !states.empty(); ++index) {
        Cut cut(chart.depth - index, chart.columns, chart.shared, chart.powers,
                chart.multipliers);
        work.charge(cut.limbs);
        const auto range = input_range(chart, index);
        Table following;
        following.reserve(std::min<U>(
            work.cap, states.size() * (range.last - range.first + 1)));
        const ParityTransition step{cut, channels, following, work};
        for (const auto &entry : states) {
            for (unsigned bit = range.first; bit <= range.last; ++bit) {
                parity_transition(entry, bit, step);
            }
        }
        states.swap(following);
        chart.powers = cut.next;
        ++work.stages;
    }
    return parity_result(states, channels, work);
}

struct ReceiverMode {
    bool integer;
    bool stream;
};

struct ReceiverInput {
    unsigned depth{};
    unsigned columns{};
    unsigned long long free_bits{};
    unsigned long long fixed_bits{};
    int shared{};
    PyObject *seed_arg{};
    PyObject *power_arg{};
    PyObject *mul_arg{};
    PyObject *mode_arg{};
    unsigned long long limit{};
    unsigned long long capacity{};
    ReceiverMode mode{};
};

inline bool parse_receiver(PyObject *args, ReceiverInput &input) {
    return PyArg_ParseTuple(args, "IIKKpOOOOKK", &input.depth, &input.columns,
                            &input.free_bits, &input.fixed_bits, &input.shared,
                            &input.seed_arg, &input.power_arg, &input.mul_arg,
                            &input.mode_arg, &input.limit,
                            &input.capacity) != 0;
}

inline unsigned validate_aperture(const ReceiverInput &input) {
    const unsigned chains = (input.shared != 0) ? 1U : 2U;
    if ((input.depth == 0U) || input.depth > carry_word_bits ||
        (input.columns == 0U) || input.columns > input.depth ||
        ((input.free_bits & input.fixed_bits) != 0U) ||
        (input.depth < carry_word_bits &&
         (((input.free_bits | input.fixed_bits) >> input.depth) != 0U)) ||
        (input.limit == 0U) || input.limit > carry_max_work ||
        (input.capacity == 0U) || input.capacity > carry_max_capacity ||
        !PyTuple_CheckExact(input.seed_arg) ||
        !PyTuple_CheckExact(input.power_arg) ||
        !PyTuple_CheckExact(input.mul_arg) ||
        !PyTuple_CheckExact(input.mode_arg) ||
        PyTuple_GET_SIZE(input.power_arg) != chains ||
        PyTuple_GET_SIZE(input.mul_arg) != chains) {
        throw std::invalid_argument("invalid native Lucas aperture");
    }
    return chains;
}

struct SeedData {
    Value seed{};
    unsigned point = identity_key;
    std::size_t channels{};
};

inline SeedData read_seed(const ReceiverInput &input) {
    SeedData result;
    result.channels = std::size_t(PyTuple_GET_SIZE(input.seed_arg));
    if (input.mode.integer
            ? result.channels > 1
            : (result.channels != 1 && result.channels != port_count)) {
        throw std::invalid_argument("invalid Lucas covector arity");
    }
    for (std::size_t index = 0; index < result.channels; ++index) {
        U port = word(PyTuple_GET_ITEM(input.seed_arg, Py_ssize_t(index)));
        if (port >= port_count) {
            throw std::invalid_argument("invalid Lucas point");
        }
        result.seed[index] = U(1) << (carry_port_stride * port);
        result.point = carry_port_stride * unsigned(port);
    }
    return result;
}

inline CarryChart read_transport(const ReceiverInput &input, unsigned chains,
                                 const SeedData &seed) {
    CarryChart chart{
        input.depth,
        input.columns,
        U(input.free_bits),
        U(input.fixed_bits),
        input.shared != 0,
        seed.channels == 0,
        {},
        {},
    };
    Wide expected = 1;
    for (unsigned index = 0; index < input.columns + unsigned(input.shared);
         ++index) {
        if (bits(expected) > carry_power_bit_limit) {
            throw std::invalid_argument("Lucas carry span overflow");
        }
        expected *= digit_alphabet_size;
    }
    for (unsigned index = 0; index < chains; ++index) {
        chart.powers[index] = wide(PyTuple_GET_ITEM(input.power_arg, index));
        chart.multipliers[index] = wide(PyTuple_GET_ITEM(input.mul_arg, index));
        if (chart.powers[index] != expected ||
            bits(expected) + input.depth > carry_transport_bit_limit ||
            ((chart.multipliers[index] & 1U) == 0U) ||
            chart.multipliers[index] >= (Wide(1) << input.depth)) {
            throw std::invalid_argument("invalid native Lucas transport");
        }
    }
    return chart;
}

struct InitialStates {
    Table parity;
    CountTable count;
    U mass{};
};

inline Key read_mode(PyObject *row, unsigned chains, const CarryChart &chart) {
    if (!PyTuple_CheckExact(row) || PyTuple_GET_SIZE(row) != chains) {
        throw std::invalid_argument("invalid Lucas mode");
    }
    Key key{};
    for (unsigned slot = 0; slot < chains; ++slot) {
        key[slot] = wide(PyTuple_GET_ITEM(row, slot));
        if (key[slot] >= (chart.powers[slot] << chart.depth)) {
            throw std::invalid_argument("foreign Lucas mode");
        }
    }
    return key;
}

inline U read_weight(PyObject *&row, U &mass) {
    if (!PyTuple_CheckExact(row) || PyTuple_GET_SIZE(row) != 2) {
        throw std::invalid_argument("invalid weighted Lucas mode");
    }
    U weight = word(PyTuple_GET_ITEM(row, 1));
    if (weight == 0U) {
        throw std::invalid_argument("zero initial Lucas mass");
    }
    add_count(mass, weight);
    row = PyTuple_GET_ITEM(row, 0);
    return weight;
}

inline InitialStates read_modes(const ReceiverInput &input,
                                const SeedData &seed, const CarryChart &chart,
                                Work &work) {
    const unsigned chains = chart.shared ? 1U : 2U;
    if (input.mode.stream && PyTuple_GET_SIZE(input.mode_arg) != 1) {
        throw std::invalid_argument("stream requires one initial mode");
    }
    if (U(PyTuple_GET_SIZE(input.mode_arg)) > work.cap) {
        throw Budget{};
    }
    InitialStates states;
    if (input.mode.integer) {
        states.count.reserve(std::size_t(PyTuple_GET_SIZE(input.mode_arg)));
    } else {
        states.parity.reserve(std::size_t(PyTuple_GET_SIZE(input.mode_arg)));
    }
    for (Py_ssize_t index = 0; index < PyTuple_GET_SIZE(input.mode_arg);
         ++index) {
        auto *row = PyTuple_GET_ITEM(input.mode_arg, index);
        const U weight =
            input.mode.integer ? read_weight(row, states.mass) : 1U;
        Key key = read_mode(row, chains, chart);
        work.charge(1);
        if (input.mode.integer) {
            if (!states.count.emplace(CountKey{key, seed.point}, weight)
                     .second) {
                throw std::invalid_argument("duplicate Lucas mode");
            }
        } else if (!states.parity.emplace(key, seed.seed).second) {
            throw std::invalid_argument("duplicate Lucas mode");
        }
    }
    return states;
}

inline PyObject *output_result(U result, const Work &work) {
    if (work.separator_joins != 0U) {
        return Py_BuildValue(
            "(KKKKOK)", static_cast<unsigned long long>(result),
            static_cast<unsigned long long>(work.used),
            static_cast<unsigned long long>(work.stages),
            static_cast<unsigned long long>(work.peak), Py_False,
            static_cast<unsigned long long>(work.separator_joins));
    }
    return Py_BuildValue("(KKKKO)", static_cast<unsigned long long>(result),
                         static_cast<unsigned long long>(work.used),
                         static_cast<unsigned long long>(work.stages),
                         static_cast<unsigned long long>(work.peak), Py_False);
}

inline PyObject *carry_receiver(PyObject *args, ReceiverMode mode) {
    ReceiverInput input;
    input.mode = mode;
    if (!parse_receiver(args, input)) {
        return nullptr;
    }
    Work work{input.limit, input.capacity};
    try {
        const unsigned chains = validate_aperture(input);
        const SeedData seed = read_seed(input);
        const CarryChart chart = read_transport(input, chains, seed);
        InitialStates states = read_modes(input, seed, chart, work);
        if (mode.integer) {
            const auto free_count =
                static_cast<unsigned>(std::popcount(U(input.free_bits)));
            if (free_count >= carry_word_bits ||
                states.mass > (std::numeric_limits<U>::max() >> free_count)) {
                throw std::invalid_argument(
                    "Lucas count mass outside native aperture");
            }
            U result =
#ifdef NC_CF_VECTOR_SEPARATOR
                mode.stream
                    ? stream_count(states.count, chart.depth, chart.columns,
                                   chart.free_bits, chart.fixed_bits,
                                   chart.shared, chart.any, chart.powers,
                                   chart.multipliers, work)
                    :
#endif
                    run_count(std::move(states.count), chart, work);
            return output_result(result, work);
        }
        const U result =
            run_parity(std::move(states.parity), chart, seed.channels, work);
        return output_result(result, work);
    } catch (const Budget &) {
        return Py_BuildValue(
            "(KKKKO)", 0ULL, static_cast<unsigned long long>(work.used),
            static_cast<unsigned long long>(work.stages),
            static_cast<unsigned long long>(work.peak), Py_True);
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
    return carry_receiver(args, {true, true});
}
#endif
inline PyObject *carry_parity(PyObject * /*unused*/, PyObject *args) {
    return carry_receiver(args, {false, false});
}
inline PyObject *carry_count(PyObject * /*unused*/, PyObject *args) {
    return carry_receiver(args, {true, false});
}
} // namespace number_compiler::cf_lucas
#endif
#endif
