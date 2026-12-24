#ifndef NUMBER_COMPILER_REV10_CLIPPED_REFLECTED_HPP
#define NUMBER_COMPILER_REV10_CLIPPED_REFLECTED_HPP

#include "diagonal_actions.hpp"
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <string_view>

namespace reflected_multiply::clipped_detail {
constexpr int INLET = 434;
constexpr int PERIOD = 1728;
constexpr int SLOTS = 112;
constexpr int EXTENT = 436;

struct Range {
    int low, high;
};

// A zero-padded inlet in the authenticated even C0 chart.  The exterior
// geometry is fixed by the already checked physical growth action.
inline Range range(int tick) {
    const int pairs = tick / 2;
    const int high = INLET - 1 + (2 * pairs) - (pairs / 2) - (pairs % 2);
    if (tick % 2 == 0) {
        return {high - INLET + 1, high};
    }
    const int quiet = 1 - (pairs % 2);
    const int end = high + 2 - quiet;
    return {end - INLET, end};
}

struct State {
    std::string_view packed;
    std::array<std::uint8_t, SLOTS> east{}, north{};
    [[nodiscard]] int digit(int position) const {
        const unsigned value =
            static_cast<unsigned char>(packed[std::size_t(position / 2)]);
        const unsigned shift = position % 2 == 0 ? 0U : 4U;
        return int((value >> shift) & 15U);
    }
};

struct Answer {
    std::array<std::array<std::uint8_t, 6>, 2> lanes{};
    std::uint64_t cells = 0, tiles = 0, faces = 0;
};

inline Answer run(State &state, int offset, int start) {
    static const Table atlas(4, 2);
    const int prior = (offset + PERIOD - 2) % PERIOD;
    const int end = std::max(offset, prior);
    Answer answer;
    for (int wave = (EXTENT - 6 + 3) / 4; (4 * wave) - EXTENT <= end; ++wave) {
        const int base = (4 * wave) - EXTENT;
        int xmin = EXTENT + end + 4, xmax = -1;
        int interior_low = 0, interior_high = EXTENT + end + 4;
        for (int tick = std::max(0, base); tick <= std::min(end, base + 6);
             ++tick) {
            const Range current = range(tick);
            xmin = std::min(xmin, current.low);
            xmax = std::max(xmax, current.high);
            interior_low = std::max(interior_low, current.low);
            interior_high = std::min(interior_high, current.high);
        }
        std::array<int, 4> marked{-1, -1, -1, -1};
        for (int lane = 0; lane < 2; ++lane) {
            const int tick = lane == 0 ? offset : prior;
            if (tick < base || tick > base + 6) {
                continue;
            }
            const int high = range(tick).high;
            const int cut = lane == 0 ? start : 412;
            marked[2 * std::size_t(lane)] = high / 4;
            marked[(2 * std::size_t(lane)) + 1] = (high - cut) / 4;
        }
        if (xmax < 0) {
            continue;
        }
        const int low = std::max(0, xmin / 4), high = std::min(wave, xmax / 4);
        if (high - low + 2 > SLOTS) {
            throw std::runtime_error("clipped reflected rank bound exceeded");
        }
        int previous_low = EXTENT + end + 4, previous_high = -1;
        for (int tick = std::max(0, base - 4); tick <= std::min(end, base + 2);
             ++tick) {
            const Range current = range(tick);
            previous_low = std::min(previous_low, current.low);
            previous_high = std::max(previous_high, current.high);
        }
        const int prior_low = std::max(0, previous_low / 4);
        const int prior_high = std::min(wave - 1, previous_high / 4);
        const auto slot = [](int value) { return std::size_t(value % SLOTS); };
        for (int tile = high; tile >= low; --tile) {
            const int column = tile * 4;
            int west = tile > prior_low && tile <= prior_high + 1
                           ? state.east[slot(tile)]
                           : 0;
            int south = tile >= prior_low && tile <= prior_high
                            ? state.north[slot(tile)]
                            : 0;
            answer.faces += 4;
            const bool full =
                base > 0 && base + 6 <= end && column >= interior_low &&
                column + 3 <= interior_high && tile != marked[0] &&
                tile != marked[1] && tile != marked[1] - 1 &&
                tile != marked[2] && tile != marked[3] && tile != marked[3] - 1;
            if (full) {
                const auto [east, north] = atlas.eval(0, west, south);
                state.east[slot(tile + 1)] = std::uint8_t(east);
                state.north[slot(tile)] = std::uint8_t(north);
                ++answer.tiles;
                answer.cells += 16;
                continue;
            }
            std::array<std::uint8_t, 4> left{}, bottom{};
            for (int index = 0; index < 4; ++index) {
                int radix = index % 2 != 0 ? 2 : 5;
                left[std::size_t(index)] = std::uint8_t(west % radix);
                west /= radix;
                radix = 10 / radix;
                bottom[std::size_t(index)] = std::uint8_t(south % radix);
                south /= radix;
            }
            unsigned east_rank = 0, east_radix = 1;
            for (int row = 0; row < 4; ++row) {
                int carry = left[std::size_t(row)];
                for (int index = 0; index < 4; ++index) {
                    const int position_index = column + index;
                    const int tick = base + index + row;
                    const bool phase = tick % 2 != 0;
                    int digit = 0;
                    if (tick == 0) {
                        if (position_index < INLET) {
                            digit = state.digit(INLET - 1 - position_index);
                        }
                    } else if (tick > 0 && tick <= end) {
                        const Range active = range(tick);
                        if (position_index >= active.low &&
                            position_index <= active.high) {
                            digit =
                                phase
                                    ? (2 * bottom[std::size_t(index)]) + carry
                                    : (2 * carry) + bottom[std::size_t(index)];
                            ++answer.cells;
                        }
                    }
                    if (tick == offset || tick == prior) {
                        const Range active = range(tick);
                        for (int lane = 0; lane < 2; ++lane) {
                            if (tick != (lane == 0 ? offset : prior)) {
                                continue;
                            }
                            const int cut = lane == 0 ? start : 412;
                            const int count = lane == 0 ? 416 - start : 3;
                            if (position_index == active.high) {
                                answer.lanes[std::size_t(lane)][0] =
                                    std::uint8_t(digit);
                            }
                            const int position = active.high - position_index;
                            if (position >= cut && position < cut + count) {
                                answer.lanes[std::size_t(lane)]
                                            [std::size_t(1 + position - cut)] =
                                    std::uint8_t(digit);
                            }
                        }
                    }
                    carry = phase ? digit % 5 : digit / 5;
                    bottom[std::size_t(index)] =
                        std::uint8_t(phase ? digit / 5 : digit % 5);
                }
                east_rank += east_radix * unsigned(carry);
                east_radix *= row % 2 != 0 ? 2U : 5U;
            }
            unsigned north_rank = 0, north_radix = 1;
            for (int index = 0; index < 4; ++index) {
                north_rank += north_radix * bottom[std::size_t(index)];
                north_radix *= index % 2 != 0 ? 5U : 2U;
            }
            state.east[slot(tile + 1)] = std::uint8_t(east_rank);
            state.north[slot(tile)] = std::uint8_t(north_rank);
        }
    }
    return answer;
}
} // namespace reflected_multiply::clipped_detail
#endif
