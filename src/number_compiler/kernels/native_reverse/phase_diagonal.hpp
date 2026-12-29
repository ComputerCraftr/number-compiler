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
constexpr std::size_t window_width = 5;
constexpr std::size_t seam_width = 8;
using Byte = std::uint8_t;
using Count = std::uint64_t;
constexpr int INVALID = -1, EMPTY = -2;

constexpr phase::Symbol reset_birth(int left, int right) {
    return phase::birth(left, right, int(left > phase::equal_sum),
                        int(right > phase::equal_sum));
}
struct ResetEndpoints {
    int left;
    int right;
};
constexpr int reset_link(ResetEndpoints endpoints, Count gap) {
    const auto [left, right] = endpoints;
    if (left == phase::equal_sum || right == phase::equal_sum) {
        return INVALID;
    }
    if (gap == 0) {
        return reset_birth(left, right).sum;
    }
    const auto left_edge =
        phase::birth(left, phase::equal_sum, int(left > phase::equal_sum),
                     int(right > phase::equal_sum));
    const auto right_edge =
        phase::birth(phase::equal_sum, right, int(left > phase::equal_sum),
                     int(right > phase::equal_sum));
    const auto interior = phase::birth(phase::equal_sum, phase::equal_sum,
                                       int(left > phase::equal_sum),
                                       int(right > phase::equal_sum));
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
constexpr int window_label(const std::array<Byte, window_width> &symbols) {
    for (int value : symbols) {
        if (value == phase::equal_sum) {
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
    std::array<std::int16_t, std::size_t{phase::sum_count} * phase::sum_count>
        table{};
    for (std::size_t left = 0; left < phase::sum_count; ++left) {
        for (std::size_t right = 0; right < phase::sum_count; ++right) {
            const int value =
                left == phase::equal_sum || right == phase::equal_sum
                    ? INVALID
                    : reset_birth(int(left), int(right)).sum;
            table[(phase::sum_count * left) + right] = std::int16_t(value);
        }
    }
    return table;
}
inline constexpr auto birth_bank = reset_birth_bank();
constexpr auto quiet_bank() {
    std::array<std::int16_t, std::size_t{phase::sum_count} * phase::sum_count *
                                 phase::sum_count>
        table{};
    for (std::size_t left = 0; left < phase::sum_count; ++left) {
        for (std::size_t center = 0; center < phase::sum_count; ++center) {
            for (std::size_t right = 0; right < phase::sum_count; ++right) {
                const int value =
                    left == phase::equal_sum || center == phase::equal_sum ||
                            right == phase::equal_sum
                        ? INVALID
                        : phase::quiet(int(center),
                                       int(left > phase::equal_sum),
                                       int(right > phase::equal_sum))
                              .sum;
                table[(((phase::sum_count * left) + center) *
                       phase::sum_count) +
                      right] = std::int16_t(value);
            }
        }
    }
    return table;
}
inline constexpr auto quiet_atoms = quiet_bank();
constexpr auto link_bank() {
    std::array<std::int16_t,
               std::size_t{2} * phase::sum_count * phase::sum_count>
        table{};
    for (std::size_t gap = 0; gap < 2; ++gap) {
        for (std::size_t left = 0; left < phase::sum_count; ++left) {
            for (std::size_t right = 0; right < phase::sum_count; ++right) {
                table[((((gap * phase::sum_count) + left) * phase::sum_count) +
                       right)] =
                    std::int16_t(reset_link({int(left), int(right)}, gap));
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
        if (symbol == phase::equal_sum) {
            return false;
        }
        if (seen == 0) {
            previous = symbol;
            ++seen;
            return true;
        }
        const int next = birth_bank[(phase::sum_count * std::size_t(previous)) +
                                    std::size_t(symbol)];
        previous = symbol;
        if (next < 0 || next == phase::equal_sum) {
            return false;
        }
        if (seen >= 3) {
            const int value =
                quiet_atoms[((((phase::sum_count * std::size_t(older)) +
                               std::size_t(recent)) *
                              phase::sum_count) +
                             std::size_t(next))];
            if (value < 0 || value == phase::equal_sum) {
                return false;
            }
            if (seen >= 4) {
                const int joined =
                    birth_bank[(phase::sum_count * std::size_t(quiet)) +
                               std::size_t(value)];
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
        if (symbol == phase::equal_sum) {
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
        return length >= window_width && reset_only && three >= 0;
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
            label_join(result.one, reset_link({left.last, right.first},
                                              left.suffix + right.prefix));
    }
    result.reset_only = left.reset_only && right.reset_only;
    result.three =
        result.reset_only ? label_join(left.three, right.three) : INVALID;
    if (result.three != INVALID) {
        std::array<Byte, seam_width> seam{};
        int count = 0;
        for (int index = 0; index < left.edge_count; ++index) {
            seam[std::size_t(count++)] = left.tail[std::size_t(index)];
        }
        for (int index = 0; index < right.edge_count; ++index) {
            seam[std::size_t(count++)] = right.head[std::size_t(index)];
        }
        for (int index = 0; index + int(window_width) <= count; ++index) {
            std::array<Byte, window_width> window{};
            std::copy_n(seam.begin() + index, window_width, window.begin());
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
