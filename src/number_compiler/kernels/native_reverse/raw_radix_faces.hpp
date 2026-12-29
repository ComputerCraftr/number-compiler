#ifndef NUMBER_COMPILER_NATIVE_REVERSE_RAW_RADIX_FACES_HPP
#define NUMBER_COMPILER_NATIVE_REVERSE_RAW_RADIX_FACES_HPP

#include "diagonal_actions.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace reflected_multiply::raw_faces {
// Zero-extended, fixed-coordinate directed source. Unlike C0 admission,
// these are exact ranks (no exterior may-sets). A face request is wave window
// on one diagonal plus one independently ordered units port. Both diagonals
// share the same root; neither an endpoint nor wave temporal row is retained.
struct Demand {
    int tick, start, count, unit;
};
struct Result {
    std::array<std::string, 2> digits;
    std::array<int, 2> units{-1, -1};
    std::uint64_t work = 0, tiles = 0, fringe = 0, represented = 0, visits = 0;
    std::uint64_t live_bytes = 0;
    bool refused = false;
};
struct Refused : std::exception {};

constexpr int quinary_base = 5;
constexpr int source_limit = 4096;
constexpr int tick_limit = 4 * source_limit;
constexpr unsigned quinary_masks = 1U << unsigned(quinary_base);
constexpr unsigned support_size = 4U * quinary_masks;
constexpr unsigned support_work = support_size * quinary_base * 2U;
constexpr unsigned last_digit = 9;
constexpr int tile_side = 4;
constexpr int tile_span = 2 * (tile_side - 1);
constexpr unsigned visit_work = 1 + 2 + 2;
using Demands = std::array<Demand, 2>;
struct Extent {
    int last;
    int end;
};
struct Cell {
    int time;
    int position;
};
struct Ports {
    int east;
    int north;
};
struct Span {
    int first;
    int last;
};
struct Tile {
    int wave;
    int index;
};
inline Extent validate(std::string_view source, int multiplier,
                       const Demands &demands, std::string_view support) {
    if ((multiplier != 2 && multiplier != quinary_base) || source.empty() ||
        source.size() > source_limit ||
        std::any_of(source.begin(), source.end(),
                    [](char digit) {
                        return static_cast<unsigned char>(digit) > last_digit;
                    }) ||
        (!support.empty() && support.size() != support_size)) {
        throw std::invalid_argument("invalid raw radix source");
    }
    int last = -1;
    int end = 0;
    for (const auto &digit : demands) {
        if (digit.tick == -1 && digit.count == 0) {
            continue;
        }
        if (digit.tick < 0 || digit.tick > tick_limit ||
            ((digit.tick % 2) != 0) || digit.start < 0 || digit.count < 1 ||
            digit.start > source_limit ||
            digit.count > source_limit - digit.start || digit.unit < 0 ||
            digit.unit >= source_limit) {
            throw std::invalid_argument("invalid raw radix face demand");
        }
        last = std::max(last, digit.tick);
        end =
            std::max(end, std::max(digit.start + digit.count, digit.unit + 1));
    }
    if (last < 0) {
        throw std::invalid_argument("empty raw radix demand");
    }

    return {last, end};
}
struct Masks {
    unsigned rank;
    unsigned half;
};
inline unsigned factor(int multiplier, Masks masks) {
    const auto [rank, half] = masks;
    unsigned qb = 0;
    unsigned sq = 0;
    for (unsigned wave = 0; wave < quinary_base; ++wave) {
        for (unsigned bit = 0; bit < 2; ++bit) {
            if (((rank >> wave) & (half >> bit) & 1U) == 0) {
                continue;
            }
            const unsigned value = multiplier == 2
                                       ? (2 * wave) + bit
                                       : (quinary_base * bit) + wave;
            qb |= 1U << (multiplier == 2 ? value / quinary_base : value % 2);
            sq |= 1U << (multiplier == 2 ? value % quinary_base : value / 2);
        }
    }

    return (quinary_masks * qb) + sq;
}
inline void verify_support(std::string_view support, int multiplier) {
    if (support.empty()) {
        return;
    }
    for (unsigned rank = 0; rank < quinary_masks; ++rank) {
        for (unsigned half = 0; half < 4; ++half) {
            if (static_cast<unsigned char>(support[(4U * rank) + half]) !=
                factor(multiplier, {rank, half})) {
                throw std::invalid_argument(
                    "invalid raw radix compiled factor");
            }
        }
    }
}
struct Cones {
    std::array<Span, 4> ranges{};
    std::size_t count = 0;
    void add(Span port, int distance) {
        const int lower = std::max(0, port.first - distance);
        ranges[count++] = {(lower + 3) / 4, port.last / 4};
    }
    bool contains(int index) const {
        for (std::size_t slot = 0; slot < count; ++slot) {
            if (ranges[slot].first <= index && index <= ranges[slot].last) {
                return true;
            }
        }
        return false;
    }
};
struct Sweep {
    std::string_view source;
    int multiplier;
    const Demands &demands;
    std::uint64_t cap;
    std::string_view support;
    Extent extent;
    int chart;
    Result out{};
    using Face = std::array<std::uint8_t, 2>;
    std::vector<Face> faces;
    void charge(std::uint64_t north) {
        if (north > cap - out.work) {
            throw Refused{};
        }
        out.work += north;
    }
    void represent(std::uint64_t north) {
        if (multiplier == quinary_base && north > cap - out.represented) {
            throw Refused{};
        }
        out.represented += north;
    }
    void capture(Cell cell, int digit) {
        const auto [time, position] = cell;
        for (std::size_t index = 0; index < demands.size(); ++index) {
            const auto &want = demands[index];
            if (want.tick != time) {
                continue;
            }
            if (position == want.unit) {
                charge(1);
                out.units[index] = digit;
            }
            if (position >= want.start && position - want.start < want.count) {
                charge(1);
                out.digits[index][std::size_t(position - want.start)] =
                    static_cast<char>(digit);
            }
        }
    }
    Cones cover(int wave) {
        Cones cones;
        for (const auto &digit : demands) {
            if (digit.tick < 0 || digit.tick < wave) {
                continue;
            }
            charge(4);
            cones.add({digit.start, digit.start + digit.count - 1},
                      digit.tick - wave);
            cones.add({digit.unit, digit.unit}, digit.tick - wave);
        }
        return cones;
    }
    Ports advance(Ports input, int time) {
        const auto [east, north] = input;
        charge(1);
        represent(1);
        ++out.fringe;
        if (support.empty()) {
            const auto result = gate({multiplier, 10 / multiplier},
                                     ((time + chart) % 2) != 0, east, north);
            return {result.first, result.second};
        }
        const bool odd = (time % 2) != 0;
        const int rank = odd ? east : north;
        const int half = odd ? north : east;
        const auto value = static_cast<unsigned char>(
            support[(4U * (1U << unsigned(rank))) + (1U << unsigned(half))]);
        const int bit =
            std::countr_zero((unsigned(value) >> unsigned(quinary_base)));
        const int quinary =
            std::countr_zero((unsigned(value) & (quinary_masks - 1U)));

        return {odd ? bit : quinary, odd ? quinary : bit};
    }
    Ports cell_step(Cell cell, Ports input) {
        const auto [time, xx] = cell;
        if (time < 0 || time > extent.last || xx >= extent.end) {
            return {};
        }
        if (time != 0) {
            return advance(input, time);
        }
        const int digit =
            xx < int(source.size())
                ? static_cast<unsigned char>(source[std::size_t(xx)])
                : 0;

        return {
            multiplier == 2 ? digit % quinary_base : digit / 2,
            multiplier == 2 ? digit / quinary_base : digit % 2,
        };
    }
    Ports fringe(const Table &table, Tile tile, Ports input) {
        int ws[4]{};
        int ns[4]{};
        int es[4]{};
        table.unpack(input.east, table.rad[chart][0], ws);
        table.unpack(input.north, table.rad[chart][1], ns);
        for (int row = 0; row < 4; ++row) {
            int east = ws[row];
            for (int col = 0; col < 4; ++col) {
                const Cell cell{tile.wave + row + col, (4 * tile.index) + col};
                const auto result = cell_step(cell, {east, ns[col]});
                east = result.east;
                ns[col] = result.north;
                if (cell.time >= 0 && cell.time <= extent.last &&
                    cell.position < extent.end && cell.time % 2 == 0) {
                    capture(cell, multiplier == 2
                                      ? east + (quinary_base * ns[col])
                                      : (2 * east) + ns[col]);
                }
            }
            es[row] = east;
        }
        return {
            table.pack(es, table.rad[chart][0]),
            table.pack(ns, table.rad[chart][1]),
        };
    }
    Ports evaluate(const Table &table, Tile tile, bool needed,
                   bool capture_wave) {
        ++out.visits;
        if (!needed) {
            charge(3);
            return {};
        }
        charge(visit_work);
        const auto [wave, index] = tile;
        const int west = index != 0 ? faces[std::size_t(index - 1)][0] : 0;
        const int south = faces[std::size_t(index)][1];
        if (wave > 0 && wave + tile_span <= extent.last && !capture_wave &&
            (4 * index) + 3 < extent.end) {
            if (west == 0 && south == 0) {
                return {};
            }
            charge(1);
            represent(std::uint64_t(tile_side) * tile_side);
            ++out.tiles;
            const auto [east, north] = table.eval(chart, {west, south});
            return {east, north};
        }
        return fringe(table, tile, {west, south});
    }
    void run(int columns) {
        charge((2U * std::uint64_t(columns)) +
               (support.empty() ? 0U : support_work));
        verify_support(support, multiplier);
        faces.resize(std::size_t(columns));
        out.live_bytes = 2U * std::uint64_t(columns);
        for (std::size_t index = 0; index < demands.size(); ++index) {
            if (demands[index].tick >= 0) {
                charge(std::uint64_t(demands[index].count));
                out.digits[index].assign(std::size_t(demands[index].count),
                                         char(0));
                out.units[index] = 0;
                out.live_bytes += std::uint64_t(demands[index].count);
            }
        }
        const Table table({4, multiplier});

        Span live{0, -1};
        for (int wave = -4; wave <= extent.last; wave += 4) {
            bool capture_wave = false;
            for (const auto &digit : demands) {
                capture_wave = capture_wave || (digit.tick >= wave &&
                                                digit.tick <= wave + tile_span);
            }
            // Zero exterior cannot create wave nonzero port. Only the two
            // seed-intersecting waves can introduce new source support.
            const int lo = wave <= 0 ? 0 : live.first;
            const int hi =
                wave <= 0 ? std::min(columns - 1, int((source.size() + 7) / 4))
                          : std::min(columns - 1, live.last + 1);
            if (hi < lo) {
                break;
            }
            // A raw radix cell at (time,position) depends only on
            // (time-1,position-1) and (time-1,position). A tile (wave,index)
            // covers time=wave+row+col, position=4*index+col. Every ancestor of
            // wave demanded coordinate value therefore has 4*index <= value and
            // 4*index+tick-wave >= value. Build the exact conservative tile
            // cover of both demand cones before touching their faces; the units
            // port has its own cone.

            const auto cones = cover(wave);
            live = {columns, -1};
            for (int index = hi; index >= lo; --index) {
                const auto [east, north] = evaluate(
                    table, {wave, index}, cones.contains(index), capture_wave);
                faces[std::size_t(index)] = {
                    static_cast<std::uint8_t>(east),
                    static_cast<std::uint8_t>(north),
                };
                if (east != 0 || north != 0) {
                    live.first = std::min(live.first, index);
                    live.last = std::max(live.last, index);
                }
            }
        }
    }
    void check() const {
        for (std::size_t index = 0; index < demands.size(); ++index) {
            if (demands[index].tick >= 0 &&
                (out.units[index] < 0 ||
                 std::any_of(
                     out.digits[index].begin(), out.digits[index].end(),
                     [](char digit) {
                         return static_cast<unsigned char>(digit) > last_digit;
                     }))) {
                throw std::logic_error("raw radix face was not captured");
            }
        }
    }
};
inline Result issue(std::string_view source, int multiplier,
                    const std::array<Demand, 2> &demands, std::uint64_t cap,
                    std::string_view support = {}) {

    const auto extent = validate(source, multiplier, demands, support);
    Sweep sweep{
        source,
        multiplier,
        demands,
        cap,
        support,
        extent,
        multiplier == 2 ? 1 : 0,
        {},
        {},
    };
    try {
        sweep.run((extent.end + 3) / 4);
        sweep.check();
    } catch (const Refused &) {
        sweep.out.digits = {};
        sweep.out.units = {-1, -1};
        sweep.out.refused = true;
    }
    return std::move(sweep.out);
}
} // namespace reflected_multiply::raw_faces
#endif
