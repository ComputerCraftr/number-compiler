#ifndef NUMBER_COMPILER_NATIVE_REVERSE_SPATIAL_BOUNDARY_ACTION_HPP
#define NUMBER_COMPILER_NATIVE_REVERSE_SPATIAL_BOUNDARY_ACTION_HPP
// Exact D4 quotient of the marked mixed-radix gate relation. A legal
// oriented inlet determines every interior mark. No determinant evaluation,
// materialized parent digit field, or occurrence index is needed.
#include "../native_common/hash_mix.hpp"
#include "flat_action_memo.hpp"
#include "reflected_multiply_engine.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <vector>

namespace reflected_multiply::spatial {
using Word = std::uint32_t;
using Key = std::uint64_t;
constexpr int decimal_base = 10;
constexpr int five_multiplier = 5;
constexpr int orientation_count = 8;
constexpr int chart_count = 4;
constexpr unsigned digit_mask = 15U;
constexpr unsigned rank_bits = 16U;
constexpr unsigned rank_mask = 65535U;
constexpr unsigned word_bits = 32U;
constexpr unsigned chart_shift = 32U;
constexpr unsigned width_shift = 34U;
constexpr unsigned height_shift = 38U;
constexpr Word phase_even_mask = 0x55555555U;
constexpr Word phase_odd_mask = 0xAAAAAAAAU;
constexpr Word low_nibbles = 0x0F0F0F0FU;
constexpr Word high_nibbles = 0xF0F0F0F0U;
constexpr Word low_bytes = 0x00FF00FFU;
constexpr Word high_bytes = 0xFF00FF00U;
constexpr unsigned byte_bits = 8U;
constexpr int max_tile_side = 7;
constexpr unsigned terminal_stage = 5;
constexpr std::size_t alias_initial_capacity = 64;
constexpr std::size_t aliases_per_extent = 8;
constexpr unsigned wide_tile_leaves = 6;
// West, south, east, north. Each face stores the marked digits in
// increasing original coordinate order, not independently guessed carries.
enum Side : std::uint8_t { west, south, east, north };
struct Point {
    int x_coordinate;
    int y_coordinate;
};
struct Dimensions {
    int width;
    int height;
};
constexpr int bit_and(int left, int right) {
    return static_cast<int>(static_cast<unsigned>(left) &
                            static_cast<unsigned>(right));
}
constexpr int bit_xor(int left, int right) {
    return static_cast<int>(static_cast<unsigned>(left) ^
                            static_cast<unsigned>(right));
}
constexpr int bit_or(int left, int right) {
    return static_cast<int>(static_cast<unsigned>(left) |
                            static_cast<unsigned>(right));
}
constexpr Point transform(Dimensions dimensions, int orientation, Point point) {
    auto [width, height] = dimensions;
    if (bit_and(orientation, 4) != 0) {
        point.x_coordinate = width - 1 - point.x_coordinate;
    }
    for (int turn = 0; turn < bit_and(orientation, 3); ++turn) {
        point = {height - 1 - point.y_coordinate, point.x_coordinate};
        std::swap(width, height);
    }
    return point;
}
constexpr int compose(int first, int second) {
    // second after first
    const int rotation =
        bit_and(second, 3) +
        ((bit_and(second, 4) != 0) ? -bit_and(first, 3) : bit_and(first, 3));
    return bit_or(bit_and(rotation, 3), bit_and(bit_xor(first, second), 4));
}
constexpr int inverse(int orientation) {
    return (bit_and(orientation, 4) != 0) ? orientation
                                          : bit_and(-orientation, 3);
}
constexpr int flip_phase(int chart, int offset) {
    return bit_xor(chart, bit_and(offset, 1));
}
constexpr Word flip_phase(Word mask, int offset) {
    return (bit_and(offset, 1) != 0) ? ((mask & phase_even_mask) << 1U) |
                                           ((mask & phase_odd_mask) >> 1U)
                                     : mask;
}
constexpr int multiplier(int chart) {
    return (bit_and(chart, 2) != 0) ? five_multiplier : 2;
}
constexpr int radix(int chart, int face, int offset) {
    const int multiplier_value = multiplier(chart);
    return (bit_and(bit_xor(bit_xor(bit_xor(chart, offset), bit_and(face, 1)),
                            static_cast<int>(face >= east)),
                    1) != 0)
               ? multiplier_value
               : decimal_base / multiplier_value;
}
constexpr int rank_count(int chart, int face, int length, int offset = 0) {
    constexpr int powers[]{1, 10, 100, 1000, 10000};
    return powers[length / 2] *
           ((bit_and(length, 1) != 0) ? radix(chart, face, offset) : 1);
}
constexpr int port(int digit, int chart, int face) {
    const int multiplier_value = multiplier(chart);
    const int base = decimal_base / multiplier_value;
    const int divisor = face < east ? multiplier_value : base;
    return (bit_xor(bit_and(face, 1), bit_and(chart, 1)) != 0)
               ? digit % divisor
               : digit / divisor;
}
// For an adjacent pair in original coordinates, retain precisely those
// (orientation, multiplier, origin phase) charts in which the seam is legal.
// Origin phase means the phase of original (0,0), even in a rotated
// view.
using PairConstraints = std::array<
    std::array<std::array<std::array<Word, decimal_base>, decimal_base>, 2>, 2>;
struct OrientedAxis {
    int axis;
    int orientation;
};
constexpr void fill_pair_orientation(PairConstraints &table,
                                     OrientedAxis selected) {
    const auto [axis, orientation] = selected;
    auto origin = transform({3, 3}, orientation, {1, 1});
    auto end = transform({3, 3}, orientation,
                         {
                             1 + static_cast<int>(axis == 0),
                             1 + static_cast<int>(axis == 1),
                         });
    int side = south;
    if (end.x_coordinate > origin.x_coordinate) {
        side = east;
    } else if (end.x_coordinate < origin.x_coordinate) {
        side = west;
    } else if (end.y_coordinate > origin.y_coordinate) {
        side = north;
    }
    for (int parity = 0; parity < 2; ++parity) {
        for (int chart = 0; chart < 4; ++chart) {
            for (int first = 0; first < decimal_base; ++first) {
                for (int second = 0; second < decimal_base; ++second) {
                    if (port(first, bit_xor(chart, parity), side) ==
                        port(second, bit_xor(bit_xor(chart, parity), 1),
                             bit_xor(side, 2))) {
                        table[std::size_t(axis)][std::size_t(parity)]
                             [std::size_t(first)][std::size_t(second)] |=
                            Word(1)
                            << static_cast<unsigned>((4 * orientation) + chart);
                    }
                }
            }
        }
    }
}
constexpr auto pair_constraints() {
    PairConstraints table{};
    for (int axis = 0; axis < 2; ++axis) {
        for (int orientation = 0; orientation < orientation_count;
             ++orientation) {
            fill_pair_orientation(table, {axis, orientation});
        }
    }
    return table;
}
inline constexpr auto constraints = pair_constraints();
struct Summary {
    std::array<Word, 4> marks{};
    Word legal = 0xFFFFFFFFU;
    int width = 1;
    int height = 1;
    bool operator==(const Summary &) const = default;
};
constexpr int length(const Summary &value, int side) {
    return (bit_and(side, 1) != 0) ? value.width : value.height;
}
constexpr int digit(Word word, int offset) {
    return int((word >> static_cast<unsigned>(4 * offset)) & digit_mask);
}
constexpr Word reverse_digits(Word word, int count) {
    word = ((word & low_nibbles) << 4U) | ((word & high_nibbles) >> 4U);
    word =
        ((word & low_bytes) << byte_bits) | ((word & high_bytes) >> byte_bits);
    word = (word << rank_bits) | (word >> rank_bits);
    return word >> (word_bits - (4U * static_cast<unsigned>(count)));
}
constexpr auto edge_transforms() {
    // For each target side, which original side supplies it and in which order.
    std::array<std::array<int, 4>, orientation_count> result{};
    constexpr std::array<Point, 4> starts{{{0, 0}, {0, 0}, {2, 0}, {0, 2}}};
    constexpr std::array<Point, 4> ends{{{0, 2}, {2, 0}, {2, 2}, {2, 2}}};
    for (int orientation = 0; orientation < orientation_count; ++orientation) {
        for (int side = 0; side < 4; ++side) {
            auto first_value =
                transform({3, 3}, orientation, starts[std::size_t(side)]);
            auto second_value =
                transform({3, 3}, orientation, ends[std::size_t(side)]);
            int target = north;
            if (first_value.x_coordinate == second_value.x_coordinate) {
                target = first_value.x_coordinate == 0 ? west : east;
            } else if (first_value.y_coordinate == 0) {
                target = south;
            }
            result[std::size_t(orientation)][std::size_t(target)] = bit_or(
                side, ((first_value.x_coordinate > second_value.x_coordinate ||
                        first_value.y_coordinate > second_value.y_coordinate)
                           ? 4
                           : 0));
        }
    }
    return result;
}
inline constexpr auto edge_map = edge_transforms();
constexpr Summary orient(const Summary &value, int orientation) {
    if (orientation == 0) {
        return value;
    }
    Summary result;
    result.width = (bit_and(orientation, 1) != 0) ? value.height : value.width;
    result.height = (bit_and(orientation, 1) != 0) ? value.width : value.height;
    auto origin = transform({value.width, value.height}, orientation, {0, 0});
    result.legal = 0;
    for (int view = 0; view < orientation_count; ++view) {
        Word mask = (value.legal >>
                     static_cast<unsigned>(4 * compose(orientation, view))) &
                    digit_mask;
        result.legal |=
            flip_phase(mask, origin.x_coordinate + origin.y_coordinate)
            << static_cast<unsigned>(4 * view);
    }
    for (int side = 0; side < 4; ++side) {
        int from = edge_map[std::size_t(orientation)][std::size_t(side)];
        auto word = value.marks[std::size_t(bit_and(from, 3))];
        result.marks[std::size_t(side)] =
            (bit_and(from, 4) != 0)
                ? reverse_digits(word, length(value, bit_and(from, 3)))
                : word;
    }
    return result;
}
constexpr Summary horizontal(const Summary &left, const Summary &right) {
    Summary result;
    result.width = left.width + right.width;
    result.height = left.height;
    result.legal = left.legal & flip_phase(right.legal, left.width);
    for (int index = 0; index < left.height; ++index) {
        result.legal &=
            constraints[0][std::size_t(bit_and(left.width - 1 + index, 1))]
                       [std::size_t(digit(left.marks[east], index))]
                       [std::size_t(digit(right.marks[west], index))];
    }
    result.marks = {
        left.marks[west],
        left.marks[south] |
            (right.marks[south] << static_cast<unsigned>(4 * left.width)),
        right.marks[east],
        left.marks[north] |
            (right.marks[north] << static_cast<unsigned>(4 * left.width)),
    };
    return result;
}
constexpr Summary vertical(const Summary &low, const Summary &high) {
    Summary result;
    result.width = low.width;
    result.height = low.height + high.height;
    result.legal = low.legal & flip_phase(high.legal, low.height);
    for (int index = 0; index < low.width; ++index) {
        result.legal &=
            constraints[1][std::size_t(bit_and(low.height - 1 + index, 1))]
                       [std::size_t(digit(low.marks[north], index))]
                       [std::size_t(digit(high.marks[south], index))];
    }
    result.marks = {
        low.marks[west] |
            (high.marks[west] << static_cast<unsigned>(4 * low.height)),
        low.marks[south],
        low.marks[east] |
            (high.marks[east] << static_cast<unsigned>(4 * low.height)),
        high.marks[north],
    };
    return result;
}
constexpr int face_rank(const Summary &value, int chart, int side) {
    int offset = 0;
    if (side == east) {
        offset = value.width - 1;
    } else if (side == north) {
        offset = value.height - 1;
    }
    int rank = 0;
    for (int index = length(value, side) - 1; index >= 0; --index) {
        rank = (rank * radix(chart, side, offset + index)) +
               port(digit(value.marks[std::size_t(side)], index),
                    bit_xor(chart, bit_and(offset + index, 1)), side);
    }
    return rank;
}
constexpr Key key(int width, int height, int chart, int west_rank,
                  int south_rank) {
    return Key(west_rank) | (Key(south_rank) << rank_bits) |
           (Key(chart) << chart_shift) | (Key(width) << width_shift) |
           (Key(height) << height_shift);
}
constexpr Word output(const Summary &value, int chart) {
    return Word(face_rank(value, chart, east)) |
           (Word(face_rank(value, chart, north)) << rank_bits);
}
struct Result {
    Summary summary;
    Word response = 0;
};
struct LeafInput {
    Dimensions dimensions;
    int chart;
    int west_rank;
    int south_rank;
};
constexpr Result leaf(LeafInput input) {
    const auto [width, height] = input.dimensions;
    const int chart = input.chart;
    int west_rank = input.west_rank;
    int south_rank = input.south_rank;
    int row[3]{};
    int inlet[3]{};
    for (int index = 0; index < height; ++index) {
        int radix_value = radix(chart, west, index);
        inlet[index] = west_rank % radix_value;
        west_rank /= radix_value;
    }
    for (int index = 0; index < width; ++index) {
        int radix_value = radix(chart, south, index);
        row[index] = south_rank % radix_value;
        south_rank /= radix_value;
    }
    Summary rows[3];
    for (int y_coordinate = 0; y_coordinate < height; ++y_coordinate) {
        int carry = inlet[y_coordinate];
        for (int x_coordinate = 0; x_coordinate < width; ++x_coordinate) {
            const int cell =
                bit_xor(chart, bit_and(x_coordinate + y_coordinate, 1));
            const int multiplier_value = multiplier(chart);
            int mark = (bit_and(cell, 1) != 0)
                           ? (multiplier_value * row[x_coordinate]) + carry
                           : (multiplier_value * carry) + row[x_coordinate];
            carry = port(mark, cell, east);
            row[x_coordinate] = port(mark, cell, north);
            Summary atom;
            atom.marks.fill(Word(mark));
            rows[y_coordinate] = (x_coordinate != 0)
                                     ? horizontal(rows[y_coordinate], atom)
                                     : atom;
        }
    }
    auto result = rows[0];
    for (int y_coordinate = 1; y_coordinate < height; ++y_coordinate) {
        result = vertical(result, rows[y_coordinate]);
    }
    return {result, output(result, chart)};
}
struct Alias {
    Key key;
    Word response;
    int orientation;
};
struct Orbit {
    std::array<Alias, word_bits> aliases{};
    std::size_t size = 0, minimum = 0;
};
constexpr Orbit orbit(const Summary &summary) {
    Orbit result;
    for (int orientation = 0; orientation < orientation_count; ++orientation) {
        Word allowed =
            (summary.legal >> static_cast<unsigned>(4 * orientation)) &
            digit_mask;
        if (allowed == 0U) {
            continue;
        }
        auto origin =
            transform({summary.width, summary.height}, orientation, {0, 0});
        allowed =
            flip_phase(allowed, origin.x_coordinate + origin.y_coordinate);
        Summary view;
        view.width =
            (bit_and(orientation, 1) != 0) ? summary.height : summary.width;
        view.height =
            (bit_and(orientation, 1) != 0) ? summary.width : summary.height;
        for (int side = 0; side < 4; ++side) {
            int from = edge_map[std::size_t(orientation)][std::size_t(side)];
            auto word = summary.marks[std::size_t(bit_and(from, 3))];
            view.marks[std::size_t(side)] =
                (bit_and(from, 4) != 0)
                    ? reverse_digits(word, length(summary, bit_and(from, 3)))
                    : word;
        }
        while (allowed != 0U) {
            int chart = std::countr_zero(allowed);
            allowed &= allowed - 1;
            Key id = key(view.width, view.height, chart,
                         face_rank(view, chart, west),
                         face_rank(view, chart, south));
            bool duplicate = false;
            for (std::size_t index = 0; index < result.size; ++index) {
                duplicate |= result.aliases[index].key == id;
            }
            if (duplicate) {
                continue;
            }
            if (result.size == 0 || id < result.aliases[result.minimum].key) {
                result.minimum = result.size;
            }
            result.aliases[result.size++] = {
                id,
                output(view, chart),
                orientation,
            };
        }
    }
    return result;
}
// Immutable, source-independent small marked Word-RAM leaves. The
// complete finite atlas is compiled once, by orbit rather than by chart.
inline constexpr int leaf_side = 3;
constexpr auto atlas_offsets() {
    std::array<std::size_t, (4 * leaf_side * leaf_side) + 1> offsets{};
    std::size_t index = 0;
    for (int width = 1; width <= leaf_side; ++width) {
        for (int height = 1; height <= leaf_side; ++height) {
            for (int chart = 0; chart < 4; ++chart) {
                offsets[index + 1] =
                    offsets[index] +
                    std::size_t(rank_count(chart, west, height) *
                                rank_count(chart, south, width));
                ++index;
            }
        }
    }
    return offsets;
}
inline constexpr auto offsets = atlas_offsets();
struct LeafAtlas {
    struct Ref {
        Word owner = 0, response = 0;
        int orientation = 0;
    };
    std::array<Ref, offsets.back()> views{};
    std::array<Summary, offsets.back() / 4> owners{};
    Word used = 0;
    static constexpr int atlas_index(int width, int height, int chart) {
        return (4 * ((leaf_side * (width - 1)) + height - 1)) + chart;
    }
    struct AtlasChart {
        Dimensions dimensions;
        int chart;
    };
    constexpr void populate(AtlasChart selection) {
        const auto [width, height] = selection.dimensions;
        const int chart = selection.chart;
        int west_count = rank_count(chart, west, height);
        int south_count = rank_count(chart, south, width);
        for (int south_rank = 0; south_rank < south_count; ++south_rank) {
            for (int west_rank = 0; west_rank < west_count; ++west_rank) {
                if (views[offsets[std::size_t(
                              atlas_index(width, height, chart))] +
                          std::size_t(west_rank + (west_count * south_rank))]
                        .owner != 0U) {
                    continue;
                }
                auto response =
                    leaf({{width, height}, chart, west_rank, south_rank});
                auto view_orbit = orbit(response.summary);
                const auto &best = view_orbit.aliases[view_orbit.minimum];
                const auto owner = used++;
                owners[owner] = orient(response.summary, best.orientation);
                for (std::size_t index = 0; index < view_orbit.size; ++index) {
                    const auto &view = view_orbit.aliases[index];
                    const int first_value = int(view.key & rank_mask);
                    const int second_value =
                        int((view.key >> rank_bits) & rank_mask);
                    const int chart_value = int((view.key >> chart_shift) & 3U);
                    const int x_coordinate =
                        int((view.key >> width_shift) & digit_mask);
                    const int y_coordinate =
                        int((view.key >> height_shift) & digit_mask);
                    views[offsets[std::size_t(atlas_index(
                              x_coordinate, y_coordinate, chart_value))] +
                          std::size_t(
                              first_value +
                              (rank_count(chart_value, west, y_coordinate) *
                               second_value))] = {
                        owner + 1,
                        view.response,
                        compose(inverse(best.orientation), view.orientation),
                    };
                }
            }
        }
    }
    constexpr LeafAtlas() {
        for (int width = 1; width <= leaf_side; ++width) {
            for (int height = 1; height <= leaf_side; ++height) {
                for (int chart = 0; chart < chart_count; ++chart) {
                    populate({{width, height}, chart});
                }
            }
        }
    }
    Result get(int width, int height, int chart, int west_rank, int south_rank,
               bool marked = true) const {
        const auto &ref =
            views[offsets[std::size_t(atlas_index(width, height, chart))] +
                  std::size_t(west_rank +
                              (rank_count(chart, west, height) * south_rank))];
        return {
            marked ? orient(owners[ref.owner - 1], ref.orientation) : Summary(),
            ref.response,
        };
    }
};
inline const LeafAtlas &leaf_atlas() {
    static const LeafAtlas atlas;
    return atlas;
}
struct Hash {
    std::size_t operator()(Key value) const {
        return std::size_t(number_compiler::native::mix64(value));
    }
};
using Work = SpatialWork;
constexpr std::size_t max_aliases = 32768;
inline std::size_t capacity(std::size_t extent) {
    return dense::macro_detail::memo_limit(std::min(
        max_aliases, alias_initial_capacity +
                         (aliases_per_extent *
                          std::min(extent, max_aliases / aliases_per_extent))));
}
class Bank {
    struct Ref {
        Word owner, response;
        int orientation;
    };
    std::size_t cap_;
    dense::macro_detail::FlatMemo<Key, Ref, Hash> aliases_;
    struct Owner {
        Key id;
        Summary summary;
    };
    std::vector<Owner> owners_;
    Work &work_;
    using SmallSquare = Word (*)(SquareRequest);
    SmallSquare packed_square_;
    // One child composition serves both the marked parent and its packed
    // endpoint projection. If the arena is full, do not reconstruct a
    // summary that cannot be retained. Previously published aliases remain
    // live.
    struct Frame {
        int width, height, chart, west_rank, south_rank;
        bool root, marked, publish = true;
        unsigned stage = 0;
        std::array<Result, 4> children{};
    };

    struct Walk {
        std::array<Frame, 3> frames{};
        std::size_t depth = 0;
        Result completed{};
    };
    static int east_rank(const Result &child) {
        return int(child.response & rank_mask);
    }
    static int north_rank(const Result &child) {
        return int(child.response >> rank_bits);
    }
    void start(Walk &walk) {
        auto &frames = walk.frames;
        auto &depth = walk.depth;
        auto &completed = walk.completed;
        Frame &frame = frames[depth];
        if (frame.width <= leaf_side && frame.height <= leaf_side) {
            ++work_.leaves;
            completed = leaf_atlas().get(frame.width, frame.height, frame.chart,
                                         frame.west_rank, frame.south_rank,
                                         frame.marked);
            frame.stage = terminal_stage;
        } else if (const auto *ref =
                       aliases_.find(key(frame.width, frame.height, frame.chart,
                                         frame.west_rank, frame.south_rank))) {
            ++work_.hits;
            work_.root_hits += static_cast<std::uint64_t>(frame.root);
            completed = {
                frame.marked
                    ? orient(owners_[ref->owner].summary, ref->orientation)
                    : Summary(),
                ref->response,
            };
            frame.stage = terminal_stage;
        } else if (!frame.marked && cap_ - aliases_.size() < 4 &&
                   frame.width == frame.height && packed_square_ != nullptr) {
            if (frame.width == 4) {
                ++work_.leaves;
            } else {
                const unsigned joins = frame.width == max_tile_side ? 3U : 1U;
                work_.joins += joins;
                work_.refusals += joins;
                work_.leaves +=
                    frame.width == max_tile_side ? wide_tile_leaves : 4U;
            }
            completed = {
                Summary(),
                packed_square_({
                    frame.width,
                    multiplier(frame.chart),
                    bit_and(frame.chart, 1),
                    frame.west_rank,
                    frame.south_rank,
                }),
            };
            frame.stage = terminal_stage;
        } else {
            if (!frame.marked && cap_ - aliases_.size() < 4) {
                ++work_.joins;
                ++work_.refusals;
                frame.publish = false;
            }
            const int low_width = frame.width == 1 ? 1 : frame.width / 2;
            const int low_height = frame.height == 1 ? 1 : frame.height / 2;
            const int west_count = rank_count(frame.chart, west, low_height);
            const int south_count = rank_count(frame.chart, south, low_width);
            frame.stage = 1;
            frames[++depth] = {
                low_width,
                low_height,
                frame.chart,
                frame.west_rank % west_count,
                frame.south_rank % south_count,
                false,
                frame.publish,
            };
            return;
        }
    }
    static bool advance(Walk &walk) {
        auto &frames = walk.frames;
        auto &depth = walk.depth;
        auto &completed = walk.completed;
        Frame &frame = frames[depth];
        frame.children[frame.stage - 1] = completed;
        const int low_width = frame.width == 1 ? 1 : frame.width / 2;
        const int low_height = frame.height == 1 ? 1 : frame.height / 2;
        const int west_count = rank_count(frame.chart, west, low_height);
        const int south_count = rank_count(frame.chart, south, low_width);
        if (frame.width == 1 && frame.stage == 1) {
            frame.stage = 2;
            frames[++depth] = {
                1,
                frame.height - low_height,
                bit_xor(frame.chart, bit_and(low_height, 1)),
                frame.west_rank / west_count,
                north_rank(frame.children[0]),
                false,
                frame.publish,
            };
            return true;
        }
        if (frame.height == 1 && frame.stage == 1) {
            frame.stage = 2;
            frames[++depth] = {
                frame.width - low_width,
                1,
                bit_xor(frame.chart, bit_and(low_width, 1)),
                east_rank(frame.children[0]),
                frame.south_rank / south_count,
                false,
                frame.publish,
            };
            return true;
        }
        if (frame.width != 1 && frame.height != 1 && frame.stage < 4) {
            const auto step = frame.stage++;
            if (step == 1) {
                frames[++depth] = {
                    frame.width - low_width,
                    low_height,
                    bit_xor(frame.chart, bit_and(low_width, 1)),
                    east_rank(frame.children[0]),
                    frame.south_rank / south_count,
                    false,
                    frame.publish,
                };
            } else if (step == 2) {
                frames[++depth] = {
                    low_width,
                    frame.height - low_height,
                    bit_xor(frame.chart, bit_and(low_height, 1)),
                    frame.west_rank / west_count,
                    north_rank(frame.children[0]),
                    false,
                    frame.publish,
                };
            } else {
                frames[++depth] = {
                    frame.width - low_width,
                    frame.height - low_height,
                    bit_xor(frame.chart, bit_and(low_width + low_height, 1)),
                    east_rank(frame.children[2]),
                    north_rank(frame.children[1]),
                    false,
                    frame.publish,
                };
            }
            return true;
        }
        return false;
    }
    static void combine(Walk &walk) {
        Frame &frame = walk.frames[walk.depth];
        Result &completed = walk.completed;
        const int low_width = frame.width == 1 ? 1 : frame.width / 2;
        const int low_height = frame.height == 1 ? 1 : frame.height / 2;
        const auto &first = frame.children[0];
        const auto &second = frame.children[1];
        if (frame.width == 1) {
            completed = {
                frame.publish ? vertical(first.summary, second.summary)
                              : Summary(),
                Word(east_rank(first) +
                     (rank_count(frame.chart, east, low_height) *
                      east_rank(second))) |
                    (Word(north_rank(second)) << rank_bits),
            };
        } else if (frame.height == 1) {
            completed = {
                frame.publish ? horizontal(first.summary, second.summary)
                              : Summary(),
                Word(east_rank(second)) |
                    (Word(north_rank(first) +
                          (rank_count(frame.chart, north, low_width) *
                           north_rank(second)))
                     << rank_bits),
            };
        } else {
            const auto &third = frame.children[2];
            const auto &fourth = frame.children[3];
            const int east_out =
                east_rank(second) +
                (rank_count(frame.chart, east, low_height, frame.width - 1) *
                 east_rank(fourth));
            const int north_out =
                north_rank(third) +
                (rank_count(frame.chart, north, low_width, frame.height - 1) *
                 north_rank(fourth));
            completed = {
                frame.publish
                    ? vertical(horizontal(first.summary, second.summary),
                               horizontal(third.summary, fourth.summary))
                    : Summary(),
                Word(east_out) | (Word(north_out) << rank_bits),
            };
        }
    }
    void publish(const Frame &frame, const Result &completed) {
        ++work_.joins;
        if ((completed.summary.legal &
             (1U << static_cast<unsigned>(frame.chart))) == 0U) {
            throw std::logic_error("illegal spatial join");
        }
        if (cap_ - aliases_.size() < 4) {
            ++work_.refusals;
        } else {
            const auto views = orbit(completed.summary);
            const auto &best = views.aliases[views.minimum];
            if (aliases_.find(best.key) != nullptr) {
                throw std::logic_error("incomplete spatial orbit publication");
            }
            if (views.size > cap_ - aliases_.size()) {
                ++work_.refusals;
            } else {
                const Word owner = Word(owners_.size());
                owners_.push_back({
                    best.key,
                    orient(completed.summary, best.orientation),
                });
                for (std::size_t index = 0; index < views.size; ++index) {
                    const auto &view = views.aliases[index];
                    aliases_.emplace(view.key,
                                     {
                                         owner,
                                         view.response,
                                         compose(inverse(best.orientation),
                                                 view.orientation),
                                     });
                }
                work_.owners = owners_.size();
                work_.aliases = aliases_.size();
            }
        }
    }
    Result get(int width, int height, int chart, int west_rank, int south_rank,
               bool root = false, bool marked = true) {
        if (width < 1 || width > max_tile_side || height < 1 ||
            height > max_tile_side) {
            throw std::invalid_argument(
                "spatial tile dimensions must be in 1..7");
        }
        Walk walk;
        walk.frames[0] = {
            width, height, chart, west_rank, south_rank, root, marked,
        };
        while (true) {
            Frame &frame = walk.frames[walk.depth];
            if (frame.stage == 0) {
                const std::size_t old_depth = walk.depth;
                start(walk);
                if (walk.depth != old_depth) {
                    continue;
                }
            } else if (frame.stage < terminal_stage) {
                if (advance(walk)) {
                    continue;
                }
                combine(walk);
                if (frame.publish) {
                    publish(frame, walk.completed);
                }
                frame.stage = terminal_stage;
            }
            if (frame.stage == terminal_stage) {
                if (walk.depth == 0) {
                    return walk.completed;
                }
                --walk.depth;
            }
        }
    }

  public:
    explicit Bank(std::size_t cap, Work &work,
                  SmallSquare small_square = nullptr)
        : cap_(cap), aliases_(cap), work_(work), packed_square_(small_square) {
        owners_.reserve(cap / 4);
        work_.bytes = aliases_.bytes() + (owners_.capacity() * sizeof(Owner)) +
                      sizeof(LeafAtlas);
    }
    Word square(int side, int multiplier_value, int phase, int west_rank,
                int south_rank) {
        ++work_.roots;
        return get(side, side,
                   (multiplier_value == five_multiplier ? 2 : 0) + phase,
                   west_rank, south_rank, true, false)
            .response;
    }
    Result rectangle(int width, int height, int chart, int west_rank,
                     int south_rank) {
        return get(width, height, chart, west_rank, south_rank);
    }
};
} // namespace reflected_multiply::spatial
#endif
