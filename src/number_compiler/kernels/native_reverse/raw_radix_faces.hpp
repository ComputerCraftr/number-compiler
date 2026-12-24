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
inline Result issue(std::string_view source, int multiplier,
                    const std::array<Demand, 2> &demands, std::uint64_t cap,
                    std::string_view support = {}) {
    if ((multiplier != 2 && multiplier != 5) || source.empty() ||
        source.size() > 4096 ||
        std::any_of(source.begin(), source.end(),
                    [](char digit) {
                        return static_cast<unsigned char>(digit) > 9U;
                    }) ||
        (!support.empty() && support.size() != 128)) {
        throw std::invalid_argument("invalid raw radix source");
    }
    int last = -1, end = 0;
    for (const auto &digit : demands) {
        if (digit.tick == -1 && digit.count == 0) {
            continue;
        }
        if (digit.tick < 0 || digit.tick > 16384 || ((digit.tick % 2) != 0) ||
            digit.start < 0 || digit.count < 1 || digit.start > 4096 ||
            digit.count > 4096 - digit.start || digit.unit < 0 ||
            digit.unit >= 4096) {
            throw std::invalid_argument("invalid raw radix face demand");
        }
        last = std::max(last, digit.tick);
        end =
            std::max(end, std::max(digit.start + digit.count, digit.unit + 1));
    }
    if (last < 0) {
        throw std::invalid_argument("empty raw radix demand");
    }
    Result out;
    const int columns = (end + 3) / 4;
    // Two one-byte ranks per column, overwritten in descending order.
    // Source bytes are immutable caller input; only selected output bytes
    // and this one antidiagonal are allocated here.
    auto charge = [&](std::uint64_t north) {
        if (north > cap - out.work) {
            throw Refused{};
        }
        out.work += north;
    };
    auto represent = [&](std::uint64_t north) {
        if (multiplier == 5 && north > cap - out.represented) {
            throw Refused{};
        }
        out.represented += north;
    };
    try {
        charge((2U * std::uint64_t(columns)) + (support.empty() ? 0U : 1280U));
        // Verify the compiled local factor, independently of the atlas. The
        // quinary mask remains the high index in both orientations.
        if (!support.empty()) {
            for (unsigned rank = 0; rank < 32; ++rank) {
                for (unsigned half = 0; half < 4; ++half) {
                    unsigned qb = 0, sq = 0;
                    for (unsigned wave = 0; wave < 5; ++wave) {
                        for (unsigned bit = 0; bit < 2; ++bit) {
                            if (((rank >> wave) & (half >> bit) & 1U) == 0) {
                                continue;
                            }
                            const unsigned value = multiplier == 2
                                                       ? (2 * wave) + bit
                                                       : (5 * bit) + wave;
                            qb |= 1U
                                  << (multiplier == 2 ? value / 5 : value % 2);
                            sq |= 1U
                                  << (multiplier == 2 ? value % 5 : value / 2);
                        }
                    }
                    if (static_cast<unsigned char>(
                            support[(4U * rank) + half]) != ((32 * qb) + sq)) {
                        throw std::invalid_argument(
                            "invalid raw radix compiled factor");
                    }
                }
            }
        }
        std::vector<std::array<std::uint8_t, 2>> faces(std::size_t(columns),
                                                       {0, 0});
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
        const Table table(4, multiplier);
        const int chart = multiplier == 2 ? 1 : 0;
        auto capture = [&](int time, int position, int digit) {
            for (std::size_t index = 0; index < demands.size(); ++index) {
                const auto &want = demands[index];
                if (want.tick != time) {
                    continue;
                }
                if (position == want.unit) {
                    charge(1);
                    out.units[index] = digit;
                }
                if (position >= want.start &&
                    position - want.start < want.count) {
                    charge(1);
                    out.digits[index][std::size_t(position - want.start)] =
                        static_cast<char>(digit);
                }
            }
        };
        int live_lo = 0, live_hi = -1;
        for (int wave = -4; wave <= last; wave += 4) {
            bool capture_wave = false;
            for (const auto &digit : demands) {
                capture_wave = capture_wave ||
                               (digit.tick >= wave && digit.tick <= wave + 6);
            }
            // Zero exterior cannot create wave nonzero port. Only the two
            // seed-intersecting waves can introduce new source support.
            const int lo = wave <= 0 ? 0 : live_lo;
            const int hi =
                wave <= 0 ? std::min(columns - 1, int((source.size() + 7) / 4))
                          : std::min(columns - 1, live_hi + 1);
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
            std::array<std::pair<int, int>, 4> cones{};
            int cone_count = 0;
            for (const auto &digit : demands) {
                if (digit.tick < 0 || digit.tick < wave) {
                    continue;
                }
                charge(4);
                auto cover = [&](int first, int last_x) {
                    const int lower = std::max(0, first - (digit.tick - wave));
                    cones[std::size_t(cone_count++)] = {(lower + 3) / 4,
                                                        last_x / 4};
                };
                cover(digit.start, digit.start + digit.count - 1);
                cover(digit.unit, digit.unit);
            }
            int next_lo = columns, next_hi = -1;
            auto store = [&](int index, int east, int north) {
                faces[std::size_t(index)] = {
                    static_cast<std::uint8_t>(east),
                    static_cast<std::uint8_t>(north),
                };
                if (east != 0 || north != 0) {
                    next_lo = std::min(next_lo, index);
                    next_hi = std::max(next_hi, index);
                }
            };
            for (int index = hi; index >= lo; --index) {
                ++out.visits;
                bool needed = false;
                for (int slot = 0; slot < cone_count; ++slot) {
                    const auto [first, last_column] = cones[std::size_t(slot)];
                    needed = needed || (first <= index && index <= last_column);
                }
                if (!needed) {
                    charge(
                        3); // geometry visit and two zero writes; no face read
                    store(index, 0, 0);
                    continue;
                }
                charge(
                    5); // visit, two reads, two writes (including zero faces)
                const int position = 4 * index;
                const int west =
                    (index != 0) ? faces[std::size_t(index - 1)][0] : 0;
                const int south = faces[std::size_t(index)][1];
                if (wave > 0 && wave + 6 <= last && !capture_wave &&
                    position + 3 < end) {
                    if ((west == 0) && (south == 0)) {
                        store(index, 0, 0);
                        continue;
                    }
                    charge(1);
                    represent(16);
                    ++out.tiles;
                    const auto [east, north] = table.eval(chart, west, south);
                    store(index, east, north);
                    continue;
                }
                int ws[4]{}, ns[4]{}, es[4]{};
                table.unpack(west, table.rad[chart][0], ws);
                table.unpack(south, table.rad[chart][1], ns);
                for (int row = 0; row < 4; ++row) {
                    int east = ws[row];
                    for (int col = 0; col < 4; ++col) {
                        const int time = wave + row + col, xx = position + col;
                        int &north = ns[col];
                        if (time < 0 || time > last || xx >= end) {
                            east = 0;
                            north = 0;
                            continue;
                        }
                        if (time == 0) {
                            const int digit = xx < int(source.size())
                                                  ? static_cast<unsigned char>(
                                                        source[std::size_t(xx)])
                                                  : 0;
                            east = multiplier == 2 ? digit % 5 : digit / 2;
                            north = multiplier == 2 ? digit / 5 : digit % 2;
                        } else {
                            charge(1);
                            represent(1);
                            ++out.fringe;
                            if (support.empty()) {
                                const auto result = gate(
                                    multiplier, 10 / multiplier,
                                    ((time + chart) % 2) != 0, east, north);
                                east = result.first;
                                north = result.second;
                            } else {
                                const bool odd = (time % 2) != 0;
                                const int rank = odd ? east : north,
                                          half = odd ? north : east;
                                const auto value = static_cast<unsigned char>(
                                    support[(4U * (1U << unsigned(rank))) +
                                            (1U << unsigned(half))]);
                                const int bit =
                                    std::countr_zero((unsigned(value) >> 5U));
                                const int quinary =
                                    std::countr_zero((unsigned(value) & 31U));
                                east = odd ? bit : quinary;
                                north = odd ? quinary : bit;
                            }
                        }
                        if ((time % 2) == 0) {
                            capture(time, xx,
                                    multiplier == 2 ? east + (5 * north)
                                                    : (2 * east) + north);
                        }
                    }
                    es[row] = east;
                }
                // Even side: output face radices agree with input face
                // radices of the adjacent square (alternating periods two).
                store(index, table.pack(es, table.rad[chart][0]),
                      table.pack(ns, table.rad[chart][1]));
            }
            live_lo = next_lo;
            live_hi = next_hi;
        }
        for (std::size_t index = 0; index < demands.size(); ++index) {
            if (demands[index].tick >= 0 &&
                (out.units[index] < 0 ||
                 std::any_of(
                     out.digits[index].begin(), out.digits[index].end(),
                     [](char digit) {
                         return static_cast<unsigned char>(digit) > 9U;
                     }))) {
                throw std::logic_error("raw radix face was not captured");
            }
        }
    } catch (const Refused &) {
        out.digits = {};
        out.units = {-1, -1};
        out.refused = true;
    }
    return out;
}
} // namespace reflected_multiply::raw_faces
#endif
