#ifndef NUMBER_COMPILER_NATIVE_REVERSE_DIAGONAL_ACTIONS_HPP
#define NUMBER_COMPILER_NATIVE_REVERSE_DIAGONAL_ACTIONS_HPP

// Ordered diagonal tile geometry and source-authorized Cartier faces.
#include "cartier_lie_ring.hpp"
#include "dense_macro_action.hpp"
#include "reflected_multiply_engine.hpp"
#include "spatial_boundary_action.hpp"
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <span>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
#ifdef __ARM_NEON
#include <arm_neon.h>
#endif

namespace reflected_multiply {
using u32 = std::uint32_t;
using I = std::int64_t;
constexpr int MAX_SIDE = 7;
constexpr int decimal_radix = 10;
constexpr int five_factor = 5;
constexpr unsigned rank_shift = 16U;
constexpr int strip_rows = 6;
constexpr int strip_ports = strip_rows + 2;
constexpr int pair_ranks = decimal_radix * decimal_radix;
constexpr int chart_ranks = pair_ranks * pair_ranks;
constexpr int half_chart = chart_ranks / 2;
constexpr std::uint64_t macro_base_bytes = 262144;
constexpr std::uint64_t macro_column_bytes = 8;
constexpr u32 RANK_MASK = 0xFFFF;

static constexpr int phase_at(I position) {
    return static_cast<int>(position % 2 != 0);
}

struct Radices {
    int multiplier;
    int base;
};
struct SquareShape {
    int side;
    int multiplier;
};
struct BoundaryRanks {
    int west;
    int south;
};
struct WaveRange {
    int lo;
    int hi;
};
struct WaveTimes {
    I start;
    I stop;
};
struct JointPoint {
    I tick;
    I column;
};
struct MacroShape {
    I width;
    int multiplier;
    int side;
    I ticks;
};
static constexpr std::pair<int, int> gate(Radices radices, bool odd, int inlet,
                                          int digit) {
    const auto [multiplier, base] = radices;
    const int combined =
        odd ? (multiplier * digit) + inlet : (multiplier * inlet) + digit;
    return odd ? std::pair{combined % base, combined / base}
               : std::pair{combined / base, combined % base};
}

// Exact responses of the first two columns to three zero-west blocks.
// Each table entry records all six east ports and both final north ports.
constexpr auto zero_west_strip_table(int multiplier) {
    std::array<std::array<int, strip_ports>, decimal_radix> table{};
    const int base = decimal_radix / multiplier;
    for (int south = 0; south < decimal_radix; ++south) {
        int row[2]{south % base, south / base};
        for (int step = 0; step < strip_rows; ++step) {
            int carry = 0;
            for (int column = 0; column < 2; ++column) {
                const auto result =
                    gate({multiplier, base}, (1 + step + column) % 2 != 0,
                         carry, row[column]);
                carry = result.first;
                row[column] = result.second;
            }
            table[std::size_t(south)][std::size_t(step)] = carry;
        }
        table[std::size_t(south)][strip_rows] = row[0];
        table[std::size_t(south)][strip_rows + 1] = row[1];
    }
    return table;
}
inline constexpr auto ZERO_WEST_DOUBLE = zero_west_strip_table(2);
inline constexpr auto ZERO_WEST_FIVE = zero_west_strip_table(five_factor);

// The same exact cell law describes both the finite table and its scalar
// oracle. Boundary ranks use least-significant mixed-radix digits first.
static constexpr std::pair<int, int> direct_square(SquareShape shape, int phase,
                                                   BoundaryRanks inputs,
                                                   bool allow_reset = false) {
    const auto [side, multiplier] = shape;
    auto [west, south] = inputs;
    if (side < 1 || side > MAX_SIDE ||
        (multiplier != 2 && multiplier != five_factor)) {
        throw std::runtime_error("invalid diagonal square");
    }
    const int base = decimal_radix / multiplier;
    const bool zero_strip =
        allow_reset && side == strip_rows && phase == 1 && west == 0;
    int west_radix[MAX_SIDE]{};
    int south_radix[MAX_SIDE]{};
    int inlet[MAX_SIDE]{};
    int row[MAX_SIDE]{};
    int east[MAX_SIDE]{};
    for (int port = 0; port < side; ++port) {
        west_radix[port] = phase_at(phase + port) != 0 ? multiplier : base;
        south_radix[port] = decimal_radix / west_radix[port];
        inlet[port] = west % west_radix[port];
        west /= west_radix[port];
        row[port] = south % south_radix[port];
        south /= south_radix[port];
    }
    std::array<int, strip_ports> strip{};
    if (zero_strip) {
        const int rank = row[0] + (base * row[1]);
        strip = multiplier == 2 ? ZERO_WEST_DOUBLE[std::size_t(rank)]
                                : ZERO_WEST_FIVE[std::size_t(rank)];
        row[0] = strip[strip_rows];
        row[1] = strip[strip_rows + 1];
    }
    for (int row_index = 0; row_index < side; ++row_index) {
        int carry =
            zero_strip ? strip[std::size_t(row_index)] : inlet[row_index];
        for (int column_index = zero_strip ? 2 : 0; column_index < side;
             ++column_index) {
            const auto out =
                gate({multiplier, base},
                     phase_at(phase + column_index + row_index) != 0, carry,
                     row[column_index]);
            carry = out.first;
            row[column_index] = out.second;
        }
        east[row_index] = carry;
    }
    const bool swap_radix = phase_at(side - 1) != 0;
    int east_rank = 0;
    int north_rank = 0;
    for (int port = side - 1; port >= 0; --port) {
        east_rank =
            (east_rank * (swap_radix ? west_radix[port] : south_radix[port])) +
            east[port];
        north_rank =
            (north_rank * (swap_radix ? south_radix[port] : west_radix[port])) +
            row[port];
    }
    return {east_rank, north_rank};
}

template <int Side, int Multiplier, int Count>
static constexpr std::array<u32, static_cast<std::size_t>(Count)>
small_table() {
    std::array<u32, static_cast<std::size_t>(Count)> table{};
    const int west_ranks =
        spatial::rank_count(Multiplier == 2 ? 0 : 2, spatial::west, Side);
    for (int column_value = 0; column_value < Count; ++column_value) {
        const auto [east, north] = direct_square(
            {Side, Multiplier}, 0,
            {column_value % west_ranks, column_value / west_ranks});
        table[static_cast<std::size_t>(column_value)] =
            u32(east) | (u32(north) << rank_shift);
    }
    return table;
}
static constexpr auto SIDE_ONE_DOUBLE = small_table<1, 2, five_factor>();
static constexpr auto SIDE_ONE_FIVE =
    small_table<1, five_factor, five_factor>();
static constexpr auto SIDE_TWO_DOUBLE = small_table<2, 2, 50>();
static constexpr auto SIDE_TWO_FIVE = small_table<2, five_factor, 50>();
static constexpr auto SIDE_THREE_DOUBLE = small_table<3, 2, 500>();
static constexpr auto SIDE_THREE_FIVE = small_table<3, five_factor, 500>();
static constexpr std::pair<int, int> small_two(int west, int south) {
    const int rank = west + (decimal_radix * south);
    const bool complement = rank >= 50;
    const auto packed = SIDE_TWO_DOUBLE[std::size_t(
        complement ? (pair_ranks - 1) - rank : rank)];
    const int east = int(packed & RANK_MASK);
    const int north = int(packed >> rank_shift);
    return complement ? std::pair{(decimal_radix - 1) - east,
                                  (decimal_radix - 1) - north}
                      : std::pair{east, north};
}
static constexpr auto side_four_forward() {
    std::array<u32, half_chart> table{};
    for (int index = 0; index < half_chart; ++index) {
        const int west = index % pair_ranks;
        const int south = index / pair_ranks;
        auto sw = small_two(west % decimal_radix, south % decimal_radix);
        auto se = small_two(sw.first, south / decimal_radix);
        auto nw = small_two(west / decimal_radix, sw.second);
        auto ne = small_two(nw.first, se.second);
        table[std::size_t(index)] =
            u32(se.first + (decimal_radix * ne.first)) |
            (u32(nw.second + (decimal_radix * ne.second)) << rank_shift);
    }
    return table;
}
static constexpr auto SIDE_FOUR_DOUBLE = side_four_forward();
template <int Phase> static constexpr int reverse_rank_four(int rank) {
    int reversed = 0;
    for (int index = 0; index < 4; ++index) {
        int radix = ((Phase + index) % 2 != 0) ? 2 : five_factor;
        reversed = (reversed * radix) + (rank % radix);
        rank /= radix;
    }
    return reversed;
}
static constexpr auto side_four_inverse() {
    std::array<u32, half_chart> table{};
    std::array<int, pair_ranks> west{};
    std::array<int, pair_ranks> south{};
    for (int rank = 0; rank < pair_ranks; ++rank) {
        west[std::size_t(rank)] = reverse_rank_four<0>(rank);
        south[std::size_t(rank)] = reverse_rank_four<1>(rank);
    }
    for (int index = 0; index < half_chart; ++index) {
        const auto packed = SIDE_FOUR_DOUBLE[std::size_t(index)];
        int target = west[packed & RANK_MASK] +
                     (pair_ranks * south[packed >> rank_shift]);
        int east = west[std::size_t(index % pair_ranks)];
        int north = south[std::size_t(index / pair_ranks)];
        if (target >= half_chart) {
            target = (chart_ranks - 1) - target;
            east = (pair_ranks - 1) - east;
            north = (pair_ranks - 1) - north;
        }
        table[std::size_t(target)] = u32(east) | (u32(north) << rank_shift);
    }
    return table;
}
static constexpr auto SIDE_FOUR_FIVE = side_four_inverse();

struct RankedPort {
    int rank;
    int total;
};
static int complement_rank(RankedPort port, u32 mask) {
    const auto [rank, total] = port;
    const auto direct = static_cast<u32>(rank);
    const auto reflected = static_cast<u32>(total - 1 - rank);
    return static_cast<int>(direct ^ ((direct ^ reflected) & mask));
}

struct Table {
    int side_length, multiplier_value, base;
    int W[2]{}, S[2]{}, E[2]{}, north_rank[2]{}, rad[2][2][MAX_SIDE]{};
    int tot = 0;
    std::span<const u32> tab;
    explicit Table(SquareShape shape)
        : side_length(shape.side), multiplier_value(shape.multiplier), base(0) {
        if (side_length < 1 || side_length > MAX_SIDE) {
            throw std::runtime_error("tile side must be 1..7");
        }
        if (multiplier_value != 2 && multiplier_value != five_factor) {
            throw std::runtime_error("invalid multiplier");
        }
        base = decimal_radix / multiplier_value;
        for (int phase_value = 0; phase_value < 2; phase_value++) {
            W[phase_value] = S[phase_value] = E[phase_value] =
                north_rank[phase_value] = 1;
            for (int column_value = 0; column_value < side_length;
                 column_value++) {
                rad[phase_value][0][column_value] =
                    (phase_at(phase_value + column_value) != 0)
                        ? multiplier_value
                        : base;
                rad[phase_value][1][column_value] =
                    decimal_radix / rad[phase_value][0][column_value];
                W[phase_value] *= rad[phase_value][0][column_value];
                S[phase_value] *= rad[phase_value][1][column_value];
            }
        }
        for (int phase_value = 0; phase_value < 2; phase_value++) {
            for (int column_value = 0; column_value < side_length;
                 column_value++) {
                E[phase_value] *= rad[phase_at(phase_value + side_length - 1)]
                                     [1][column_value];
                north_rank[phase_value] *=
                    rad[phase_at(phase_value + side_length - 1)][0]
                       [column_value];
            }
        }
        tot = W[0] * S[0];
        switch (side_length) {
        case 1:
            tab = multiplier_value == 2 ? std::span<const u32>(SIDE_ONE_DOUBLE)
                                        : std::span<const u32>(SIDE_ONE_FIVE);
            break;
        case 2:
            tab = multiplier_value == 2 ? std::span<const u32>(SIDE_TWO_DOUBLE)
                                        : std::span<const u32>(SIDE_TWO_FIVE);
            break;
        case 3:
            tab = multiplier_value == 2
                      ? std::span<const u32>(SIDE_THREE_DOUBLE)
                      : std::span<const u32>(SIDE_THREE_FIVE);
            break;
        case 4:
            tab = multiplier_value == 2 ? std::span<const u32>(SIDE_FOUR_DOUBLE)
                                        : std::span<const u32>(SIDE_FOUR_FIVE);
            break;
        default:
            break; // macro geometry: acquire only demanded boundary actions
        }
    }
    void unpack(int position_value, const int *rd, int *out) const {
        if (side_length < 1 || side_length > MAX_SIDE) {
            throw std::runtime_error("invalid diagonal boundary width");
        }
        for (int index_value = 0; index_value < side_length; index_value++) {
            out[index_value] = position_value % rd[index_value];
            position_value /= rd[index_value];
        }
    }
    int pack(const int *position_value, const int *rd) const {
        if (side_length < 1 || side_length > MAX_SIDE) {
            throw std::runtime_error("invalid diagonal boundary width");
        }
        int code_value = 0;
        for (int index_value = side_length - 1; index_value >= 0;
             index_value--) {
            code_value =
                (code_value * rd[index_value]) + position_value[index_value];
        }
        return code_value;
    }
    static u32 code(int east_output, int north_output) {
        return u32(east_output) | (u32(north_output) << rank_shift);
    }
    std::pair<int, int> eval(int phase_value, BoundaryRanks inputs) const {
        auto [west, south] = inputs;
        if (phase_value != 0) {
            std::swap(west, south);
        }
        int column_value = west + (W[0] * south);
        const u32 mask = 0U - static_cast<u32>(column_value >= tot / 2);
        const u32 digit_value =
            tab[std::size_t(complement_rank({column_value, tot}, mask))];
        const int first_value = complement_rank(
            {static_cast<int>(digit_value & RANK_MASK), E[0]}, mask);
        const int north = complement_rank(
            {static_cast<int>(digit_value >> rank_shift), north_rank[0]}, mask);
        return (phase_value != 0) ? std::make_pair(north, first_value)
                                  : std::make_pair(first_value, north);
    }
    std::size_t payload_bytes() const { return tab.size() * sizeof(u32); }
};

// Capacity refusal needs only the directed endpoint, not a marked parent.
// Contract the same small immutable actions with compile-time seam radices.
// In particular side seven uses 3x4 and 4x3 rectangles made from two 3x2
// and two 2x3 leaves. No table for a side-five-or-larger tile is allocated.
template <int Width, int Height, int Chart>
static u32 packed_rectangle(int west, int south) {
    using spatial::leaf_atlas;
    using spatial::leaf_side;
    using spatial::LeafAtlas;
    using spatial::multiplier;
    using spatial::offsets;
    using spatial::rank_count;
    if constexpr (Width <= leaf_side && Height <= leaf_side) {
        constexpr auto index =
            offsets[LeafAtlas::atlas_index(Width, Height, Chart)];
        constexpr int ranks = rank_count(Chart, spatial::west, Height);
        return leaf_atlas()
            .views[index + std::size_t(west + (ranks * south))]
            .response;
    } else if constexpr (Width == 4 && Height == 4) {
        constexpr int phase = Chart % 2;
        constexpr const auto &table =
            multiplier(Chart) == 2 ? SIDE_FOUR_DOUBLE : SIDE_FOUR_FIVE;
        if constexpr (phase != 0) {
            std::swap(west, south);
        }
        const int rank = west + (pair_ranks * south);
        const bool reflected = rank >= half_chart;
        const u32 value =
            table[std::size_t(reflected ? (chart_ranks - 1) - rank : rank)];
        const int east_value = int(value & RANK_MASK);
        const int tick_count = int(value >> rank_shift);
        const int first_value =
            reflected ? (pair_ranks - 1) - east_value : east_value;
        const int second_value =
            reflected ? (pair_ranks - 1) - tick_count : tick_count;
        return phase != 0 ? Table::code(second_value, first_value)
                          : Table::code(first_value, second_value);
    } else if constexpr (Width == 4 && Height < 4) {
        constexpr int ranks = rank_count(Chart, spatial::south, 2);
        const auto first_value =
            packed_rectangle<2, Height, Chart>(west, south % ranks);
        const auto second_value = packed_rectangle<2, Height, Chart>(
            int(first_value & RANK_MASK), south / ranks);
        constexpr int north_ranks =
            rank_count(Chart, spatial::north, 2, Height - 1);
        return Table::code(int(second_value & RANK_MASK),
                           int(first_value >> rank_shift) +
                               (north_ranks * int(second_value >> rank_shift)));
    } else if constexpr (Height == 4 && Width < 4) {
        constexpr int ranks = rank_count(Chart, spatial::west, 2);
        const auto first_value =
            packed_rectangle<Width, 2, Chart>(west % ranks, south);
        const auto second_value = packed_rectangle<Width, 2, Chart>(
            west / ranks, int(first_value >> rank_shift));
        constexpr int east_ranks =
            rank_count(Chart, spatial::east, 2, Width - 1);
        return Table::code(int(first_value & RANK_MASK) +
                               (east_ranks * int(second_value & RANK_MASK)),
                           int(second_value >> rank_shift));
    } else {
        static_assert(Width == Height && Width > 4 && Width <= MAX_SIDE);
        constexpr int low = Width / 2;
        constexpr int high = Width - low;
        constexpr int shifted = spatial::flip_phase(Chart, low);
        constexpr int west_value = rank_count(Chart, spatial::west, low);
        constexpr int south_value = rank_count(Chart, spatial::south, low);
        const auto first_value = packed_rectangle<low, low, Chart>(
            west % west_value, south % south_value);
        const auto second_value = packed_rectangle<high, low, shifted>(
            int(first_value & RANK_MASK), south / south_value);
        const auto third_value = packed_rectangle<low, high, shifted>(
            west / west_value, int(first_value >> rank_shift));
        const auto digit_value = packed_rectangle<high, high, Chart>(
            int(third_value & RANK_MASK), int(second_value >> rank_shift));
        constexpr int east_value =
            rank_count(Chart, spatial::east, low, Width - 1);
        constexpr int tick_count =
            rank_count(Chart, spatial::north, low, Height - 1);
        return Table::code(int(second_value & RANK_MASK) +
                               (east_value * int(digit_value & RANK_MASK)),
                           int(third_value >> rank_shift) +
                               (tick_count * int(digit_value >> rank_shift)));
    }
}

template <int Side>
static u32 packed_square_chart(int chart, BoundaryRanks inputs) {
    const auto [west, south] = inputs;
    switch (chart) {
    case 0:
        return packed_rectangle<Side, Side, 0>(west, south);
    case 1:
        return packed_rectangle<Side, Side, 1>(west, south);
    case 2:
        return packed_rectangle<Side, Side, 2>(west, south);
    default:
        return packed_rectangle<Side, Side, 3>(west, south);
    }
}
// The four frontier arrays represent adjacent diagonal tile boundaries.
[[maybe_unused]] static void full_wave(const Table &tile_value, int phase_value,
                                       WaveRange range, const int *west,
                                       const int *south, int *east,
                                       int *north) {
    const auto [lo, hi] = range;
    int offset_value = lo;
#ifdef __ARM_NEON
    // Transposition exchanges both inputs and both outputs. Each stored rank
    // fits its own 16-bit field, so packed complement has no cross-field
    // borrow.
    const int *first = phase_value == 0 ? west : south;
    const int *second = phase_value == 0 ? south : west;
    int *low = phase_value == 0 ? east : north;
    int *high = phase_value == 0 ? north : east;
    const auto last = vdupq_n_s32(tile_value.tot - 1);
    const auto top = vdupq_n_u32(
        Table::code(tile_value.E[0] - 1, tile_value.north_rank[0] - 1));
    for (; offset_value <= hi - 3; offset_value += 4) {
        const auto rank =
            vmlaq_n_s32(vld1q_s32(first + offset_value),
                        vld1q_s32(second + offset_value), tile_value.W[0]);
        const auto reflected = vsubq_s32(last, rank);
        const auto index = vminq_s32(rank, reflected);
        const uint32x4_t entries = {
            tile_value.tab[static_cast<std::size_t>(vgetq_lane_s32(index, 0))],
            tile_value.tab[static_cast<std::size_t>(vgetq_lane_s32(index, 1))],
            tile_value.tab[static_cast<std::size_t>(vgetq_lane_s32(index, 2))],
            tile_value.tab[static_cast<std::size_t>(vgetq_lane_s32(index, 3))],
        };
        const auto response = vbslq_u32(vcgtq_s32(rank, reflected),
                                        vsubq_u32(top, entries), entries);
        vst1q_s32(low + offset_value, vreinterpretq_s32_u32(vandq_u32(
                                          response, vdupq_n_u32(RANK_MASK))));
        vst1q_s32(high + offset_value,
                  vreinterpretq_s32_u32(vshrq_n_u32(response, 16)));
    }
#endif
    for (; offset_value <= hi; offset_value++) {
        auto first_value = tile_value.eval(
            phase_value, {west[offset_value], south[offset_value]});
        east[offset_value] = first_value.first;
        north[offset_value] = first_value.second;
    }
}
// A closed source action supplies faces of the SAME diagonal tiles that
// the Word-RAM table would otherwise open. Coordinates are geometric
// locators only. The face bank is indexed by the pointed cyclic action,
// half-step orientation and primitive spatial phase, never a physical
// tile position or a represented temporal history.
class DiagonalMacros {
    using Plan = dense::cartier_detail::Plan;
    struct Face {
        int east = -1, north = -1;
    };
    struct Range {
        int lo, hi;
        std::size_t region;
    };
    Plan plan_;
    I width_;
    int multiplier_, side_;
    std::vector<std::vector<Face>> faces_;
    std::vector<std::pair<I, I>> intervals_;

    const cartier::Cycle &graph_for(std::size_t region_index) const {
        const auto &cycle =
            plan_.graphs[plan_.regions[region_index].graph].cycle;
        if (!cycle.has_value()) {
            throw std::logic_error("Cartier region lost its admitted graph");
        }
        return cycle.value();
    }

    std::size_t phase(std::size_t region_value, JointPoint location) const {
        const auto [tick, column] = location;
        const auto &reg = plan_.regions[region_value];
        const auto phase_value =
            I(graph_for(region_value).states.front().word.size());
        const I column_value = width_ + tick - 1 - column - I(reg.begin);
        const auto residue = column_value % phase_value;
        return (reg.phase +
                std::size_t(residue < 0 ? residue + phase_value : residue)) %
               std::size_t(phase_value);
    }
    // Read the paired joint mark, not two independently reconstructed
    // carry streams. At an odd tick the first sheet consumes the right
    // carry of the preceding even-tick mark in the reversed Laurent chart.
    template <int M>
    int digit(std::size_t region_value, JointPoint location) const {
        const auto [tick, column] = location;
        const auto &graph = graph_for(region_value);
        const auto even = tick - phase_at(tick);
        const auto mark = graph.template joint<M>(
            std::size_t(even / 2), phase(region_value, {even, column}));
        if (tick == even) {
            return mark.digit;
        }
        return (M * (mark.digit % (decimal_radix / M))) + (mark.right % M);
    }
    struct Ranges {
        std::array<Range, dense::cartier_detail::max_regions> items{};
        std::size_t size = 0;
        void push(Range region_value) { items[size++] = region_value; }
        auto begin() const { return items.begin(); }
        auto end() const { return items.begin() + size; }
        auto begin() { return items.begin(); }
        auto end() { return items.begin() + size; }
    };
    Ranges ranges(I z0, I tick_count) const {
        Ranges result;
        const I second_value = side_;
        // The entire square lies inside the one-sided dependency cone.
        // The output fringe uses the same action, truncated at tick n.
        if (z0 <= 0 || z0 > tick_count) {
            return result;
        }
        for (std::size_t index_value = 0; index_value < intervals_.size();
             ++index_value) {
            const auto [low_value, high_value] = intervals_[index_value];
            // min(x-t) is attained at the top edge; max(x) at the east edge.
            const I first =
                (low_value + z0 + second_value - 1 + second_value - 1) /
                second_value;
            const I last = (high_value / second_value) - 1;
            if (first <= last) {
                result.push({int(first), int(last), index_value});
            }
        }
        return result;
    }
    Face face(const Table &tile_value, std::size_t region_value, I tick,
              I column, Stats &st) {
        const auto &reg = plan_.regions[region_value];
        const auto &graph = graph_for(region_value);
        const auto phase_value = graph.states.front().word.size();
        const auto third_value = graph.states.size();
        const auto pairs = std::size_t(tick / 2);
        const auto offset_value = pairs % third_value;
        const auto &state = graph.states[offset_value];
        const auto point =
            (phase(region_value, {tick - phase_at(tick), column}) +
             state.phase +
             (((pairs / third_value) % phase_value) * graph.delta)) %
            phase_value;
        auto &response =
            faces_[reg.graph]
                  [(((2 * offset_value) + std::size_t(phase_at(tick))) *
                    phase_value) +
                   point];
        if (response.east >= 0) {
            ++st.macro_hits;
            ++st.macro_hit_words;
            return response;
        }
        int ea[MAX_SIDE]{};
        int no[MAX_SIDE]{};
        auto read = [&](I at, I position_value) {
            return multiplier_ == 2
                       ? digit<2>(region_value, {at, position_value})
                       : digit<five_factor>(region_value, {at, position_value});
        };
        for (int index_value = 0; index_value < side_; ++index_value) {
            const I time = tick + side_ - 1 + index_value;
            const int digit_value = read(time, column + side_ - 1);
            const int east_value = read(time, column + index_value);
            ea[index_value] = (phase_at(time) != 0)
                                  ? digit_value % tile_value.base
                                  : digit_value / tile_value.base;
            no[index_value] = (phase_at(time) != 0)
                                  ? east_value / tile_value.base
                                  : east_value % tile_value.base;
        }
        const auto parity = phase_at(tick + side_ - 1);
        response = {
            tile_value.pack(ea, tile_value.rad[parity][1]),
            tile_value.pack(no, tile_value.rad[parity][0]),
        };
        ++st.cartier_port_builds;
        ++st.macro_actions;
        return response;
    }

  public:
    DiagonalMacros(Plan plan, MacroShape shape, Stats &st)
        : plan_(std::move(plan)), width_(shape.width),
          multiplier_(shape.multiplier), side_(shape.side) {
        const auto width = shape.width;
        const auto tick_count = shape.ticks;
        faces_.resize(plan_.graphs.size());
        st.macro_bytes =
            macro_base_bytes + (macro_column_bytes * std::uint64_t(width));
        for (std::size_t index_value = 0; index_value < plan_.graphs.size();
             ++index_value) {
            const auto &gate_value = plan_.graphs[index_value];
            if (!gate_value.cycle) {
                continue;
            }
            const auto &cycle = *gate_value.cycle;
            faces_[index_value].resize(2 * cycle.states.size() *
                                       cycle.states.front().word.size());
            st.macro_bytes += faces_[index_value].size() * sizeof(Face);
        }
        for (const auto &region_value : plan_.regions) {
            intervals_.emplace_back(width - I(region_value.end),
                                    width - I(region_value.begin));
            st.cartier_digits +=
                region_value.end - region_value.begin - std::size_t(tick_count);
        }
        // The existing Cartier plan is ordered in the reverse chart.
        st.cartier_regions = plan_.regions.size();
    }
    bool live(WaveTimes times, int offset_value) const {
        const auto [z0, tick_count] = times;
        if (z0 <= 0 || z0 > tick_count) {
            return false;
        }
        const I position_value = I(offset_value) * side_;
        return std::any_of(
            intervals_.begin(), intervals_.end(), [&](const auto &bounds) {
                return position_value - z0 - side_ + 1 >= bounds.first &&
                       position_value + side_ <= bounds.second;
            });
    }
    void publish(std::string &out, I tick_count) const {
        // This is final output, not a temporal row used for action lookup.
        for (std::size_t region_value = 0; region_value < intervals_.size();
             ++region_value) {
            const auto [low_value, high_value] = intervals_[region_value];
            const auto &graph = graph_for(region_value);
            const auto phase_value = I(graph.states.front().word.size());
            const auto first = low_value + tick_count;
            // Evaluate one primitive output word, then publish its copies.
            for (I position_value = first;
                 position_value < std::min(high_value, first + phase_value);
                 ++position_value) {
                const int digit_value =
                    multiplier_ == 2
                        ? digit<2>(region_value, {tick_count, position_value})
                        : digit<five_factor>(region_value,
                                             {tick_count, position_value});
                out[std::size_t(position_value)] = char('0' + digit_value);
            }
            for (I position_value = first + phase_value;
                 position_value < high_value; position_value += phase_value) {
                out.copy(out.data() + position_value,
                         std::size_t(std::min(phase_value,
                                              high_value - position_value)),
                         std::size_t(first));
            }
        }
    }

    // Execute unresolved runs by the original SIMD/table kernel. Contract
    // each admitted run before opening its tiles. Only faces crossing into
    // a nonadmitted tile of the next diagonal are emitted. Interior ranks
    // are deliberately not materialized, and cannot be read by a leaf.
    template <class Leaf>
    void wave(const Table &tile_value, WaveTimes times, WaveRange range,
              int *east, int *north, Stats &st, Leaf leaf) {
        const auto [z0, tick_count] = times;
        const auto [first_value, third_value] = range;
        auto current = ranges(z0, tick_count);
        auto next = ranges(z0 + side_, tick_count);
        std::reverse(current.begin(), current.end());
        int cursor = first_value;
        bool joined = false;
        auto receive = [&](std::size_t region_value, int offset_value) {
            auto function_value =
                face(tile_value, region_value, z0, I(offset_value) * side_, st);
            const int live =
                int(std::clamp<I>(tick_count - z0 - side_ + 2, 0, side_));
            if (live < side_) {
                // On the output diagonal, gates after n are zero. They
                // occupy the high mixed-radix digits of each face rank.
                const auto parity = phase_at(z0 + side_ - 1);
                int east_value = 1;
                int code_value = 1;
                for (int index_value = 0; index_value < live; ++index_value) {
                    east_value *= tile_value.rad[parity][1][index_value];
                    code_value *= tile_value.rad[parity][0][index_value];
                }
                function_value.east %= east_value;
                function_value.north %= code_value;
            }
            return function_value;
        };
        for (auto region_value : current) {
            region_value.lo = std::max(region_value.lo, first_value);
            region_value.hi = std::min(region_value.hi, third_value);
            if (region_value.lo > region_value.hi) {
                continue;
            }
            leaf(cursor, region_value.lo - 1);
            const auto span =
                std::uint64_t(I(region_value.hi) - I(region_value.lo) + 1);
            if (z0 + (I(2) * (side_ - 1)) < tick_count) {
                st.cartier_band_words += span; // avoided complete table actions
            }
            st.macro_skipped += span * std::uint64_t(side_);
            joined = true;
            // At the next full wave this cone's minimum tile index has
            // advanced by one, its maximum has not changed. Thus only the
            // first north face and last east face can escape this range.
            // On the output fringe, publish() has already issued the endpoint;
            // only the same escaping faces, clipped to the requested tick,
            // are needed by unresolved tiles.
            const auto it = std::find_if(
                next.begin(), next.end(), [&](const Range &position_value) {
                    return position_value.region == region_value.region;
                });
            if (z0 + side_ > tick_count) {
                // No successor wave consumes these ranks. The protected
                // endpoint was issued by publish(), before opening tiles.
                east[region_value.hi + 1] = north[region_value.lo] = 0;
            } else if (it == next.end()) {
                for (int offset_value = region_value.lo;
                     offset_value <= region_value.hi; ++offset_value) {
                    const auto function_value =
                        receive(region_value.region, offset_value);
                    east[offset_value + 1] = function_value.east;
                    north[offset_value] = function_value.north;
                }
            } else {
                // A clipped active interval can intersect either edge. Do
                // not emit its artificial endpoints if the next tile is
                // still guarded. No loop over the protected interior.
                if (region_value.lo < it->lo) {
                    const auto function_value =
                        receive(region_value.region, region_value.lo);
                    north[region_value.lo] = function_value.north;
                }
                if (region_value.hi + 1 > it->hi) {
                    const auto function_value =
                        receive(region_value.region, region_value.hi);
                    east[region_value.hi + 1] = function_value.east;
                }
            }
            cursor = region_value.hi + 1;
        }
        leaf(cursor, third_value);
        if (joined) {
            ++st.macro_bands;
        }
    }
};

} // namespace reflected_multiply
#endif
