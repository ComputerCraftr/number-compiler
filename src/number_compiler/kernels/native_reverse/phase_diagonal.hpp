#ifndef NUMBER_COMPILER_NATIVE_PHASE_DIAGONAL_HPP
#define NUMBER_COMPILER_NATIVE_PHASE_DIAGONAL_HPP

#include "pair_half_kick.hpp"
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>

// A source-issued action retains exact boundary collars and a uniform
// interior label. Both intermediate reset guards are required for the
// three-row contraction; unresolved EQ seams are left for the caller.
namespace causal_add::diagonal {
using Byte = std::uint8_t;
using Count = std::uint64_t;
constexpr int INVALID = -1, EMPTY = -2;

constexpr phase::Symbol reset_birth(int left, int right) {
    return phase::birth(left, right, int(left > 9), int(right > 9));
}
constexpr int reset_link(int left, int right, Count gap) {
    if (left == 9 || right == 9) {
        return INVALID;
    }
    if (gap == 0) {
        return reset_birth(left, right).sum;
    }
    const auto left_edge = phase::birth(left, 9, int(left > 9), int(right > 9));
    const auto right_edge =
        phase::birth(9, right, int(left > 9), int(right > 9));
    const auto interior = phase::birth(9, 9, int(left > 9), int(right > 9));
    return left_edge.sum == right_edge.sum &&
                   (gap == 1 || left_edge.sum == interior.sum)
               ? left_edge.sum
               : INVALID;
}
constexpr int label_join(int left, int right) {
    if (left == EMPTY) {
        return right;
    }
    if (right == EMPTY) {
        return left;
    }
    return left == right ? left : INVALID;
}
constexpr int window_label(const std::array<Byte, 5> &symbols) {
    for (int value : symbols) {
        if (value == 9) {
            return INVALID;
        }
    }
    std::array<phase::Symbol, 4> birth{};
    for (std::size_t index = 0; index < birth.size(); ++index) {
        birth[index] = reset_birth(symbols[index], symbols[index + 1]);
        if (birth[index].eq != 0U) {
            return INVALID;
        }
    }
    const auto left = phase::quiet(birth[1].sum, birth[0].gt, birth[2].gt);
    const auto right = phase::quiet(birth[2].sum, birth[1].gt, birth[3].gt);
    if (left.eq != 0U || right.eq != 0U) {
        return INVALID;
    }
    return reset_birth(left.sum, right.sum).sum;
}
constexpr auto reset_birth_bank() {
    std::array<std::int16_t, std::size_t{19} * 19> table{};
    for (std::size_t left = 0; left < 19; ++left) {
        for (std::size_t right = 0; right < 19; ++right) {
            const int value = left == 9 || right == 9
                                  ? INVALID
                                  : reset_birth(int(left), int(right)).sum;
            table[(19 * left) + right] = std::int16_t(value);
        }
    }
    return table;
}
inline constexpr auto birth_bank = reset_birth_bank();
constexpr auto quiet_bank() {
    std::array<std::int16_t, std::size_t{19} * 19 * 19> table{};
    for (std::size_t left = 0; left < 19; ++left) {
        for (std::size_t center = 0; center < 19; ++center) {
            for (std::size_t right = 0; right < 19; ++right) {
                const int value = left == 9 || center == 9 || right == 9
                                      ? INVALID
                                      : phase::quiet(int(center), int(left > 9),
                                                     int(right > 9))
                                            .sum;
                table[(((19 * left) + center) * 19) + right] =
                    std::int16_t(value);
            }
        }
    }
    return table;
}
inline constexpr auto quiet_atoms = quiet_bank();
constexpr auto link_bank() {
    std::array<std::int16_t, std::size_t{2} * 19 * 19> table{};
    for (std::size_t gap = 0; gap < 2; ++gap) {
        for (std::size_t left = 0; left < 19; ++left) {
            for (std::size_t right = 0; right < 19; ++right) {
                table[((((gap * 19) + left) * 19) + right)] =
                    std::int16_t(reset_link(int(left), int(right), gap));
            }
        }
    }
    return table;
}
inline constexpr auto links = link_bank();
struct RollingThree {
    int previous = -1, older = -1, recent = -1, quiet = -1, label = EMPTY,
        seen = 0;
    bool push(int symbol) {
        if (symbol == 9) {
            return false;
        }
        if (seen == 0) {
            previous = symbol;
            ++seen;
            return true;
        }
        const int next =
            birth_bank[(19 * std::size_t(previous)) + std::size_t(symbol)];
        previous = symbol;
        if (next < 0 || next == 9) {
            return false;
        }
        if (seen >= 3) {
            const int value = quiet_atoms[(
                (((19 * std::size_t(older)) + std::size_t(recent)) * 19) +
                std::size_t(next))];
            if (value < 0 || value == 9) {
                return false;
            }
            if (seen >= 4) {
                const int joined =
                    birth_bank[(19 * std::size_t(quiet)) + std::size_t(value)];
                if (label != EMPTY && label != joined) {
                    return false;
                }
                label = joined;
            }
            quiet = value;
        }
        older = recent;
        recent = next;
        ++seen;
        return true;
    }
};
struct Summary {
    Count length = 0;
    int first = -1, last = -1;
    Count prefix = 0, suffix = 0;
    int one = EMPTY, three = EMPTY;
    std::array<Byte, 4> head{}, tail{};
    int edge_count = 0;
    bool reset_only = true;
    static Summary atom(Byte symbol) {
        Summary result;
        result.length = 1;
        result.edge_count = 1;
        result.head[0] = result.tail[0] = symbol;
        if (symbol == 9) {
            result.prefix = result.suffix = 1;
            result.reset_only = false;
            result.three = INVALID;
        } else {
            result.first = result.last = symbol;
        }
        return result;
    }
    bool birth_ready() const {
        return length >= 2 && prefix == 0 && suffix == 0 && one >= 0;
    }
    bool triple_ready() const {
        return length >= 5 && reset_only && three >= 0;
    }
};
inline Summary join(const Summary &left, const Summary &right) {
    if (left.length == 0U) {
        return right;
    }
    if (right.length == 0U) {
        return left;
    }
    Summary result;
    result.length = left.length + right.length;
    result.first = left.first >= 0 ? left.first : right.first;
    result.last = right.last >= 0 ? right.last : left.last;
    result.prefix = left.first < 0 ? left.length + right.prefix : left.prefix;
    result.suffix = right.last < 0 ? right.length + left.suffix : right.suffix;
    result.one = label_join(left.one, right.one);
    if (left.last >= 0 && right.first >= 0) {
        result.one =
            label_join(result.one, reset_link(left.last, right.first,
                                              left.suffix + right.prefix));
    }
    result.reset_only = left.reset_only && right.reset_only;
    result.three =
        result.reset_only ? label_join(left.three, right.three) : INVALID;
    if (result.three != INVALID) {
        std::array<Byte, 8> seam{};
        int count = 0;
        for (int index = 0; index < left.edge_count; ++index) {
            seam[std::size_t(count++)] = left.tail[std::size_t(index)];
        }
        for (int index = 0; index < right.edge_count; ++index) {
            seam[std::size_t(count++)] = right.head[std::size_t(index)];
        }
        for (int index = 0; index + 5 <= count; ++index) {
            std::array<Byte, 5> window{};
            std::copy_n(seam.begin() + index, 5, window.begin());
            result.three = label_join(result.three, window_label(window));
        }
    }
    result.edge_count = int(std::min<Count>(4, result.length));
    for (int index = 0; index < result.edge_count; ++index) {
        result.head[std::size_t(index)] =
            index < left.edge_count
                ? left.head[std::size_t(index)]
                : right.head[std::size_t(index - left.edge_count)];
        const int right_index = index - (result.edge_count - right.edge_count);
        result.tail[std::size_t(index)] =
            right_index >= 0
                ? right.tail[std::size_t(right_index)]
                : left.tail[std::size_t(std::int64_t(left.edge_count) +
                                        right_index)];
    }
    return result;
}
inline int quiet_core(const std::array<Byte, 4> &symbols) {
    const auto left = reset_birth(symbols[0], symbols[1]);
    const auto center = reset_birth(symbols[1], symbols[2]);
    const auto right = reset_birth(symbols[2], symbols[3]);
    return phase::quiet(center.sum, left.gt, right.gt).sum;
}
} // namespace causal_add::diagonal
#endif
