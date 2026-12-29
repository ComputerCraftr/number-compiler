#ifndef NUMBER_COMPILER_REV10_CLIPPED_REFLECTED_HPP
#define NUMBER_COMPILER_REV10_CLIPPED_REFLECTED_HPP

#include "diagonal_actions.hpp"
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <string_view>
#include <utility>

namespace reflected_multiply::clipped_detail {
constexpr int INLET = 434;
constexpr int PERIOD = 1728;
constexpr int SLOTS = 112;
constexpr int EXTENT = 436;
constexpr int side = 4;
constexpr int span = 2 * (side - 1);
constexpr int prior_cut = 412;
constexpr int cut_end = 416;
constexpr unsigned nibble_mask = 15U;
constexpr int lane_size = 6;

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
        return int((value >> shift) & nibble_mask);
    }
};

struct Answer {
    std::array<std::array<std::uint8_t, lane_size>, 2> lanes{};
    std::uint64_t cells = 0, tiles = 0, faces = 0;
};

struct Request {
    int offset;
    int start;
};
struct Lane {
    int tick;
    int cut;
    int count;
};
struct Cover {
    Range occupied;
    Range interior;
};
inline Cover cover(Range ticks) {
    Cover result{{EXTENT + PERIOD + side, -1}, {0, EXTENT + PERIOD + side}};
    for (int tick = std::max(0, ticks.low); tick <= ticks.high; ++tick) {
        const auto current = range(tick);
        result.occupied.low = std::min(result.occupied.low, current.low);
        result.occupied.high = std::max(result.occupied.high, current.high);
        result.interior.low = std::max(result.interior.low, current.low);
        result.interior.high = std::min(result.interior.high, current.high);
    }
    return result;
}
inline std::size_t slot(int value) { return std::size_t(value % SLOTS); }
struct Cell {
    int tick;
    int position;
};
struct Wave {
    int base;
    Range interior;
    Range prior;
    std::array<int, 4> marked{-1, -1, -1, -1};
    bool full(int tile, int end) const {
        const int column = tile * side;
        return base > 0 && base + span <= end && column >= interior.low &&
               column + side - 1 <= interior.high && tile != marked[0] &&
               tile != marked[1] && tile != marked[1] - 1 &&
               tile != marked[2] && tile != marked[3] && tile != marked[3] - 1;
    }
};
struct Receiver {
    State &state;
    const Table &atlas;
    std::array<Lane, 2> lanes;
    int end;
    Answer answer{};

    void capture(Cell cell, int digit) {
        for (std::size_t index = 0; index < lanes.size(); ++index) {
            const auto &lane = lanes[index];
            if (cell.tick != lane.tick) {
                continue;
            }
            const int position = range(cell.tick).high - cell.position;
            if (position == 0) {
                answer.lanes[index][0] = std::uint8_t(digit);
            }
            if (position >= lane.cut && position < lane.cut + lane.count) {
                answer.lanes[index][std::size_t(1 + position - lane.cut)] =
                    std::uint8_t(digit);
            }
        }
    }
    int read(Cell cell, BoundaryRanks input) {
        if (cell.tick == 0) {
            return cell.position < INLET
                       ? state.digit(INLET - 1 - cell.position)
                       : 0;
        }
        if (cell.tick < 0 || cell.tick > end) {
            return 0;
        }
        const auto active = range(cell.tick);
        if (cell.position < active.low || cell.position > active.high) {
            return 0;
        }
        ++answer.cells;
        return cell.tick % 2 != 0 ? (2 * input.south) + input.west
                                  : (2 * input.west) + input.south;
    }
    std::pair<int, int> fringe(Cell origin, BoundaryRanks input) {
        int left[side]{};
        int bottom[side]{};
        int east[side]{};
        atlas.unpack(input.west, atlas.rad[0][0], left);
        atlas.unpack(input.south, atlas.rad[0][1], bottom);
        for (int row = 0; row < side; ++row) {
            int carry = left[row];
            for (int index = 0; index < side; ++index) {
                const Cell cell{
                    origin.tick + index + row,
                    origin.position + index,
                };
                const int digit = read(cell, {carry, bottom[index]});
                capture(cell, digit);
                const bool odd = cell.tick % 2 != 0;
                carry = odd ? digit % five_factor : digit / five_factor;
                bottom[index] = odd ? digit / five_factor : digit % five_factor;
            }
            east[row] = carry;
        }
        return {atlas.pack(east, atlas.rad[0][0]),
                atlas.pack(bottom, atlas.rad[0][1])};
    }
    void visit(const Wave &wave, int tile) {
        const auto [low, high] = wave.prior;
        const int west =
            tile > low && tile <= high + 1 ? state.east[slot(tile)] : 0;
        const int south =
            tile >= low && tile <= high ? state.north[slot(tile)] : 0;
        answer.faces += 4;
        const bool full = wave.full(tile, end);
        const auto [east, north] =
            full ? atlas.eval(0, {west, south})
                 : fringe({wave.base, tile * side}, {west, south});
        if (full) {
            ++answer.tiles;
            answer.cells += std::uint64_t(side) * side;
        }
        state.east[slot(tile + 1)] = std::uint8_t(east);
        state.north[slot(tile)] = std::uint8_t(north);
    }
    void sweep(int index) {
        const int base = (side * index) - EXTENT;
        const auto current = cover({base, std::min(end, base + span)});
        if (current.occupied.high < 0) {
            return;
        }
        const int low = std::max(0, current.occupied.low / side);
        const int high = std::min(index, current.occupied.high / side);
        if (high - low + 2 > SLOTS) {
            throw std::runtime_error("clipped reflected rank bound exceeded");
        }
        const auto prior =
            cover({base - side, std::min(end, base + span - side)}).occupied;
        Wave wave{
            base,
            current.interior,
            {
                std::max(0, prior.low / side),
                std::min(index - 1, prior.high / side),
            },
        };
        for (std::size_t lane = 0; lane < lanes.size(); ++lane) {
            const auto &port = lanes[lane];
            if (port.tick < base || port.tick > base + span) {
                continue;
            }
            const int last = range(port.tick).high;
            wave.marked[2 * lane] = last / side;
            wave.marked[(2 * lane) + 1] = (last - port.cut) / side;
        }
        for (int tile = high; tile >= low; --tile) {
            visit(wave, tile);
        }
    }
};
inline Answer run(State &state, Request request) {
    static const Table atlas({side, 2});
    const int prior = (request.offset + PERIOD - 2) % PERIOD;
    const int end = std::max(request.offset, prior);
    Receiver receiver{
        state,
        atlas,
        {
            {
                {request.offset, request.start, cut_end - request.start},
                {prior, prior_cut, 3},
            },
        },
        end,
    };
    for (int wave = (EXTENT - span + side - 1) / side;
         (side * wave) - EXTENT <= end; ++wave) {
        receiver.sweep(wave);
    }
    return receiver.answer;
}
} // namespace reflected_multiply::clipped_detail
#endif
