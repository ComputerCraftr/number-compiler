#ifndef NUMBER_COMPILER_NATIVE_JOINT_SLAB_HPP
#define NUMBER_COMPILER_NATIVE_JOINT_SLAB_HPP

#include "pair_half_kick.hpp"
#include "q19_four_tile.hpp"
#include <cstddef>
#include <cstdint>
#include <vector>

namespace causal_add::joint {
constexpr std::uint32_t core_low_sum = 8U;
constexpr std::uint32_t core_mid_sum = 17U;
constexpr unsigned clock_1011 = 13U;
constexpr unsigned clock_1110 = 7U;
constexpr unsigned clock_0101 = 5U;
constexpr unsigned clock_1001 = 9U;
constexpr std::size_t collar_limit = 128;
constexpr std::size_t core_margin = 8;
constexpr std::size_t minimum_core = 48;
constexpr std::size_t minimum_span = minimum_core + (2 * core_margin);
struct Work {
    std::uint64_t probes = 0;
    std::uint64_t columns = 0;
    std::uint64_t collar_cells = 0;
    std::uint64_t bands = 0;
    std::uint64_t clock_13 = 0;
    std::uint64_t clock_7 = 0;
    std::uint64_t clock_two_births = 0;
    std::uint64_t clock_one_birth = 0;
    std::uint64_t births = 0;
};

constexpr bool admitted(std::uint32_t sum) {
    return sum == core_low_sum || sum == core_mid_sum ||
           sum == phase::maximum_sum;
}

// One authenticated physical four-tick action over a folded pair field.
// The fast formula applies only to a protected non-EQ core. Both physical
// collars and the two carry inlets are checked before the endpoint is issued.
inline std::size_t count(const std::vector<std::uint32_t> &state) {
    return state.size();
}
inline std::size_t count(const q19_tile::Field &state) {
    return state.width / 2U;
}
inline std::uint32_t read(const std::vector<std::uint32_t> &state,
                          std::size_t index) {
    return state[index];
}
inline std::uint32_t read(const q19_tile::Field &state, std::size_t index) {
    return state.get(index);
}
inline std::vector<std::uint32_t>
make_next(const std::vector<std::uint32_t> & /*unused*/, std::size_t pairs,
          std::size_t /*unused*/) {
    return std::vector<std::uint32_t>(pairs);
}
inline q19_tile::Field make_next(const q19_tile::Field & /*unused*/,
                                 std::size_t /*unused*/, std::size_t width) {
    return q19_tile::Field(width);
}
inline void write(std::vector<std::uint32_t> &state, std::size_t index,
                  std::uint32_t value) {
    state[index] = value;
}
inline void write(q19_tile::Field &state, std::size_t index,
                  std::uint32_t value) {
    state.put(index, value);
}
inline void set_center(std::vector<std::uint32_t> & /*unused*/,
                       std::size_t /*unused*/, int /*unused*/) {}
inline void set_center(q19_tile::Field &state, std::size_t index, int center) {
    if (center >= 0) {
        state.put(index, unsigned(2 * center));
    }
}

struct CoreBounds {
    std::size_t size;
    std::size_t cut;
    std::size_t inner;
};
template <typename State>
inline bool find_core(const State &state, Work &work, CoreBounds &bounds) {
    const auto size = count(state);
    if (size < minimum_span ||
        read(state, 0) < static_cast<std::uint32_t>(phase::equal_sum)) {
        return false;
    }
    std::size_t left = 1;
    std::size_t right = 1;
    for (;;) {
        // A later start has even less room for the protected core.
        if (left >= collar_limit || left > size - minimum_span) {
            return false;
        }
        ++work.probes;
        if (!admitted(read(state, left))) {
            ++left;
            continue;
        }
        right = left + 1;
        while (right < size && admitted(read(state, right))) {
            ++right;
            ++work.probes;
        }
        if (right - left >= minimum_span) {
            break;
        }
        left = right;
    }
    if (size - right > collar_limit) {
        return false;
    }
    bounds = {size, left + core_margin, right - core_margin};
    return true;
}
struct OuterResult {
    std::vector<int> values;
    unsigned clock;
    unsigned births;
};
template <typename State>
inline OuterResult advance_outer(const State &state, std::size_t cut,
                                 Work &work) {
    OuterResult result{std::vector<int>(cut), 0, 0};
    auto &outer = result.values;
    std::vector<int> low(cut);
    std::vector<int> high(cut);
    for (std::size_t index = 0; index < cut; ++index) {
        outer[index] = static_cast<int>(read(state, index));
    }
    auto &clock = result.clock;
    auto &births = result.births;
    for (unsigned tick = 0; tick < 4; ++tick) {
        int forward = 0;
        int backward = tick != 0U ? 1
                                  : static_cast<int>(read(state, cut) >
                                                     static_cast<std::uint32_t>(
                                                         phase::equal_sum));
        for (std::size_t index = 0; index < cut; ++index) {
            low[index] = phase::digit(outer[index], forward);
            forward = phase::carry(outer[index], forward);
        }
        for (std::size_t index = cut; index-- > 0;) {
            high[index] = phase::digit(outer[index], backward);
            backward = phase::carry(outer[index], backward);
        }
        clock |= static_cast<unsigned>(backward) << tick;
        births += static_cast<unsigned>(backward);
        for (std::size_t index = 0; index < cut; ++index) {
            int upper = high[index];
            if (backward != 0) {
                upper = index != 0 ? high[index - 1] : 1;
            }
            outer[index] = low[index] + upper;
        }
        work.collar_cells += cut;
    }
    return result;
}
struct MiddleInlet {
    int center;
    unsigned clock;
};
struct MiddleResult {
    std::vector<int> values;
    std::vector<int> digits;
};
template <typename State>
inline bool advance_middle(const State &state, CoreBounds bounds,
                           MiddleInlet inlet, Work &work,
                           MiddleResult &result) {
    const auto [center, clock] = inlet;
    const auto size = bounds.size;
    const auto inner = bounds.inner;
    const auto kept = size - (inner - 4);
    result.values.resize((2 * kept) + static_cast<unsigned>(center >= 0));
    auto &middle = result.values;
    auto &middle_digits = result.digits;
    for (std::size_t index = 0; index < kept; ++index) {
        middle[index] = middle[middle.size() - 1 - index] =
            static_cast<int>(read(state, inner - 4 + index));
    }
    if (center >= 0) {
        middle[kept] = 2 * center;
    }
    for (unsigned tick = 0; tick < 4; ++tick) {
        const bool birth = ((clock >> tick) & 1U) != 0U;
        const int boundary = middle.front();
        if ((tick == 0U && boundary == phase::equal_sum) ||
            (tick != 0U && boundary <= phase::equal_sum)) {
            return false;
        }
        int carry = static_cast<int>(boundary > phase::equal_sum);
        middle_digits.resize(middle.size() - 1);
        for (std::size_t index = 1; index < middle.size(); ++index) {
            middle_digits[index - 1] = phase::digit(middle[index], carry);
            carry = phase::carry(middle[index], carry);
        }
        if (carry != static_cast<int>(boundary > phase::equal_sum)) {
            return false;
        }
        work.collar_cells += middle_digits.size();
        if (!birth) {
            middle_digits.pop_back();
        }
        middle.resize(middle_digits.size());
        for (std::size_t index = 0; index < middle.size(); ++index) {
            middle[index] =
                middle_digits[index] + middle_digits[middle.size() - 1 - index];
        }
    }
    return true;
}
template <typename State>
inline bool apply(State &state, int &center, Work &work,
                  unsigned *completed_clock = nullptr) {
    CoreBounds bounds{};
    if (!find_core(state, work, bounds)) {
        return false;
    }
    const auto [size, cut, inner] = bounds;
    auto outer_result = advance_outer(state, cut, work);
    const auto clock = outer_result.clock;
    const auto births = outer_result.births;
    const auto &outer = outer_result.values;
    if ((clock == clock_1011 || clock == clock_1110) &&
        read(state, 0) != phase::maximum_sum) {
        return false;
    }
    if (clock != clock_1011 && clock != clock_1110 && clock != clock_0101 &&
        clock != 3U && clock != clock_1001 && clock != 1U) {
        return false;
    }
    MiddleResult middle_result;
    if (!advance_middle(state, bounds, {center, clock}, work, middle_result)) {
        return false;
    }
    const auto &middle = middle_result.values;
    const auto &middle_digits = middle_result.digits;
    const auto next_count = inner + (middle.size() / 2);
    auto next = make_next(state, next_count,
                          (2U * size) + unsigned(center >= 0) + births);
    for (std::size_t index = 0; index < cut; ++index) {
        write(next, index, static_cast<std::uint32_t>(outer[index]));
    }
    unsigned mask = 0;
    for (std::size_t index = cut - births; index < cut; ++index) {
        mask = (mask << 1U) |
               static_cast<unsigned>(read(state, index) != phase::maximum_sum);
    }
    for (std::size_t index = cut; index < inner; ++index) {
        mask = ((mask << 1U) | static_cast<unsigned>(read(state, index) !=
                                                     phase::maximum_sum)) &
               ((1U << (births + 1U)) - 1U);
        unsigned weighted = (mask & 1U) + ((mask >> 1U) & 1U);
        if (births == 2U) {
            weighted += ((mask >> 1U) & 1U) + ((mask >> 2U) & 1U);
        } else if (births == 3U) {
            weighted += (2U * ((mask >> 1U) & 1U)) +
                        (3U * ((mask >> 2U) & 1U)) + ((mask >> 3U) & 1U);
        }
        write(next, index,
              phase::maximum_sum - ((1U << (4U - births)) * weighted));
    }
    for (std::size_t index = 0; index < middle.size() / 2; ++index) {
        write(next, inner + index, static_cast<std::uint32_t>(middle[index]));
    }
    const int next_center =
        (middle.size() % 2U) != 0U ? middle_digits[middle.size() / 2] : -1;
    if ((2 * next_count) + static_cast<unsigned>(next_center >= 0) !=
            (2 * size) + static_cast<unsigned>(center >= 0) + births ||
        next_count == 0U || read(next, 0U) == 0U) {
        return false;
    }
    work.columns += inner - cut;
    ++work.bands;
    work.births += births;
    if (clock == clock_1011) {
        ++work.clock_13;
    } else if (clock == clock_1110) {
        ++work.clock_7;
    } else if (births == 2U) {
        ++work.clock_two_births;
    } else {
        ++work.clock_one_birth;
    }
    set_center(next, next_count, next_center);
    state = std::move(next);
    center = next_center;
    if (completed_clock != nullptr) {
        *completed_clock = clock;
    }
    return true;
}
} // namespace causal_add::joint
#endif
