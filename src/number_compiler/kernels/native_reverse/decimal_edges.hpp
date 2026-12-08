#ifndef NUMBER_COMPILER_DECIMAL_EDGES_HPP
#define NUMBER_COMPILER_DECIMAL_EDGES_HPP

#include <cstddef>
#include <string>
#include <string_view>
#include <utility>

namespace decimal_edges {
struct State {
    std::string high;
    std::string low;
    std::size_t width;
    std::size_t cells = 0;
    std::size_t high_offset = 0;

    [[nodiscard]] std::string_view leading() const {
        return std::string_view(high).substr(high_offset, low.size());
    }
};

inline bool reflected_step(const State &source, State &target, int multiplier,
                           std::size_t max_width) {
    const std::size_t zeros = source.low.find_first_not_of('\0');
    if (zeros == std::string::npos || zeros + 1 >= source.low.size()) {
        return false;
    }
    const int divisor = 10 / multiplier;
    const int birth = source.low[zeros] / divisor;
    const std::size_t prefix = birth == 0 ? 0 : 1;
    const std::size_t length = source.low.size() - zeros - 1;
    const std::size_t width = source.width - zeros + prefix;
    if (width > max_width || length > width / 2) {
        return false;
    }
    const auto high = source.leading();
    target.high.resize(length);
    target.low.resize(length);
    if (prefix != 0) {
        target.high[0] = static_cast<char>(birth);
    }
    for (std::size_t offset = prefix; offset < length; ++offset) {
        const std::size_t source_offset = zeros + offset - prefix;
        target.high[offset] =
            static_cast<char>((multiplier * source.low[source_offset] % 10) +
                              (source.low[source_offset + 1] / divisor));
    }
    int carry = 0;
    for (std::size_t offset = 0; offset < length; ++offset) {
        const int digit = (multiplier * high[offset]) + carry;
        target.low[offset] = static_cast<char>(digit % 10);
        carry = digit / 10;
    }
    target.width = width;
    target.high_offset = 0;
    target.cells = source.cells + (2 * length);
    return true;
}

inline bool add_step(const State &source, State &target,
                     std::size_t max_width) {
    const auto high = source.leading();
    std::size_t reset = source.low.size() - 1;
    while (reset > 0 && high[reset] + source.low[reset] == 9) {
        --reset;
    }
    if (reset == 0) {
        return false;
    }
    target.high.resize(reset + 1);
    target.low.resize(reset);
    int inward = high[reset] + source.low[reset] > 9 ? 1 : 0;
    int outward = 0;
    for (std::size_t offset = 0; offset < reset; ++offset) {
        const std::size_t source_offset = reset - offset - 1;
        const int left =
            high[source_offset] + source.low[source_offset] + inward;
        const int right = high[offset] + source.low[offset] + outward;
        target.high[source_offset + 1] = static_cast<char>(left % 10);
        target.low[offset] = static_cast<char>(right % 10);
        inward = left / 10;
        outward = right / 10;
    }
    const std::size_t birth = inward == 0 ? 0 : 1;
    const std::size_t width = source.width + birth;
    target.cells = source.cells + (2 * reset);
    if (width > max_width) {
        return false;
    }
    if (birth != 0) {
        target.high[0] = static_cast<char>(inward);
    }
    target.width = width;
    target.high_offset = 1 - birth;
    target.cells += birth;
    return true;
}

inline State advance(std::string_view high, std::string_view low,
                     std::size_t width, std::size_t ticks, int multiplier,
                     std::size_t max_width) {
    if (width > max_width || ticks >= low.size()) {
        return {{}, {}, 0};
    }
    State source{std::string(high), std::string(low), width};
    State target{};
    for (std::size_t tick = 0; tick < ticks; ++tick) {
        target.cells = source.cells;
        const bool admitted =
            multiplier == 1
                ? add_step(source, target, max_width)
                : reflected_step(source, target, multiplier, max_width);
        if (!admitted) {
            return {{}, {}, 0, target.cells};
        }
        std::swap(source, target);
    }
    return source;
}
} // namespace decimal_edges

#endif
