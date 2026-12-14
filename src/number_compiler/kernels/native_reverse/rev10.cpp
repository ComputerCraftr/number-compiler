// Physical reverse/multiply endpoint engine (C++20).
// Diagonal boundary actions adapted from the supplied collision prototype.
// Finite Laurent support; no physical width replay or temporal carry bank.
#include "rev10.hpp"
#include "cartier_lie_ring.hpp"
#include "dense_digitplanes.hpp"
#include "dense_macro_action.hpp"
#include "dense_macro_bank.hpp"
#include "paired_boolean_action.hpp"
#include "relative_return.hpp"
#include "spatial_boundary_action.hpp"
#include <memory>
#include <span>
#ifdef __ARM_NEON
#include <arm_neon.h>
#endif
#include <algorithm>
#include <array>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <limits>
#include <optional>
#include <ratio>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>
using namespace std;
namespace rev10 {
using u32 = uint32_t;
using u64 = uint64_t;
using I = int64_t;
using Clock = chrono::steady_clock;
#ifdef NUMBER_COMPILER_REV10_DISPATCH_TEST
// Linked only by the focused dispatch test; no installed API or metric.
void dispatch_test_event(int event);
bool dispatch_test_bad_coverage = false;
std::uint64_t dispatch_test_committed = 0;
std::uint64_t dispatch_test_resumed = 0;
std::uint64_t dispatch_test_text_decodes = 0;
std::uint64_t dispatch_test_packed_fallbacks = 0;
std::uint64_t dispatch_test_fringe_buffers = 0;
std::uint64_t dispatch_test_final_encodes = 0;
std::uint64_t dispatch_test_source_preparations = 0;
#define REV10_DISPATCH_EVENT(event) dispatch_test_event(event)
#else
#define REV10_DISPATCH_EVENT(event) ((void)0)
#endif
constexpr int MAX_SIDE = 7;
constexpr u32 RANK_MASK = 0xFFFF;

static constexpr int phase_at(I position) {
    return static_cast<int>(position % 2 != 0);
}

static constexpr pair<int, int> gate(int multiplier, int base, bool odd,
                                     int inlet, int digit) {
    const int combined =
        odd ? (multiplier * digit) + inlet : (multiplier * inlet) + digit;
    return odd ? pair{combined % base, combined / base}
               : pair{combined / base, combined % base};
}

// The same exact cell law describes both the finite table and its scalar
// oracle. Boundary ranks use least-significant mixed-radix digits first.
static constexpr pair<int, int> direct_square(int side, int multiplier,
                                              int phase, int west, int south) {
    if (side < 1 || side > MAX_SIDE || (multiplier != 2 && multiplier != 5)) {
        throw runtime_error("invalid diagonal square");
    }
    const int base = 10 / multiplier;
    int west_radix[MAX_SIDE]{}, south_radix[MAX_SIDE]{};
    int inlet[MAX_SIDE]{}, row[MAX_SIDE]{}, east[MAX_SIDE]{};
    for (int port = 0; port < side; ++port) {
        west_radix[port] = phase_at(phase + port) != 0 ? multiplier : base;
        south_radix[port] = 10 / west_radix[port];
        inlet[port] = west % west_radix[port];
        west /= west_radix[port];
        row[port] = south % south_radix[port];
        south /= south_radix[port];
    }
    for (int row_index = 0; row_index < side; ++row_index) {
        int carry = inlet[row_index];
        for (int column_index = 0; column_index < side; ++column_index) {
            const auto out =
                gate(multiplier, base,
                     phase_at(phase + column_index + row_index) != 0, carry,
                     row[column_index]);
            carry = out.first;
            row[column_index] = out.second;
        }
        east[row_index] = carry;
    }
    const bool swap_radix = phase_at(side - 1) != 0;
    int east_rank = 0, north_rank = 0;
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
static constexpr array<u32, static_cast<std::size_t>(Count)> small_table() {
    array<u32, static_cast<std::size_t>(Count)> table{};
    const int west_ranks =
        spatial::rank_count(Multiplier == 2 ? 0 : 2, spatial::west, Side);
    for (int column_value = 0; column_value < Count; ++column_value) {
        const auto [east, north] =
            direct_square(Side, Multiplier, 0, column_value % west_ranks,
                          column_value / west_ranks);
        table[static_cast<size_t>(column_value)] =
            u32(east) | (u32(north) << 16U);
    }
    return table;
}
static constexpr auto SIDE_ONE_DOUBLE = small_table<1, 2, 5>();
static constexpr auto SIDE_ONE_FIVE = small_table<1, 5, 5>();
static constexpr auto SIDE_TWO_DOUBLE = small_table<2, 2, 50>();
static constexpr auto SIDE_TWO_FIVE = small_table<2, 5, 50>();
static constexpr auto SIDE_THREE_DOUBLE = small_table<3, 2, 500>();
static constexpr auto SIDE_THREE_FIVE = small_table<3, 5, 500>();
static constexpr pair<int, int> small_two(int west, int south) {
    const int rank = west + (10 * south);
    const bool complement = rank >= 50;
    const auto packed =
        SIDE_TWO_DOUBLE[std::size_t(complement ? 99 - rank : rank)];
    const int east = int(packed & RANK_MASK), north = int(packed >> 16U);
    return complement ? pair{9 - east, 9 - north} : pair{east, north};
}
static constexpr auto side_four_forward() {
    array<u32, 5000> table{};
    for (int index = 0; index < 5000; ++index) {
        const int west = index % 100, south = index / 100;
        auto sw = small_two(west % 10, south % 10);
        auto se = small_two(sw.first, south / 10);
        auto nw = small_two(west / 10, sw.second);
        auto ne = small_two(nw.first, se.second);
        table[std::size_t(index)] = u32(se.first + (10 * ne.first)) |
                                    (u32(nw.second + (10 * ne.second)) << 16U);
    }
    return table;
}
static constexpr auto SIDE_FOUR_DOUBLE = side_four_forward();
static constexpr int reverse_rank_four(int rank, int phase) {
    int reversed = 0;
    for (int index = 0; index < 4; ++index) {
        int radix = ((phase + index) % 2 != 0) ? 2 : 5;
        reversed = (reversed * radix) + (rank % radix);
        rank /= radix;
    }
    return reversed;
}
static constexpr auto side_four_inverse() {
    array<u32, 5000> table{};
    array<int, 100> west{}, south{};
    for (int rank = 0; rank < 100; ++rank) {
        west[std::size_t(rank)] = reverse_rank_four(rank, 0);
        south[std::size_t(rank)] = reverse_rank_four(rank, 1);
    }
    for (int index = 0; index < 5000; ++index) {
        const auto packed = SIDE_FOUR_DOUBLE[std::size_t(index)];
        int target = west[packed & RANK_MASK] + (100 * south[packed >> 16U]);
        int east = west[std::size_t(index % 100)],
            north = south[std::size_t(index / 100)];
        if (target >= 5000) {
            target = 9999 - target;
            east = 99 - east;
            north = 99 - north;
        }
        table[std::size_t(target)] = u32(east) | (u32(north) << 16U);
    }
    return table;
}
static constexpr auto SIDE_FOUR_FIVE = side_four_inverse();

static int complement_rank(int rank, int total, u32 mask) {
    const auto direct = static_cast<u32>(rank);
    const auto reflected = static_cast<u32>(total - 1 - rank);
    return static_cast<int>(direct ^ ((direct ^ reflected) & mask));
}

static double ms(Clock::time_point start, Clock::time_point finish) {
    return chrono::duration<double, milli>(finish - start).count();
}
static void require(bool condition, const char *msg) {
    if (!condition) {
        throw runtime_error(msg);
    }
}
static string decimal(string digits) {
    require(!digits.empty(), "empty seed");
    for (char digit : digits) {
        require(digit >= '0' && digit <= '9',
                "seed must contain decimal digits only");
    }
    auto first = digits.find_first_not_of('0');
    if (first == string::npos) {
        return "0";
    }
    digits.erase(0, first);
    return digits;
}
static string core(string digits) {
    while (digits.size() > 1 && digits.back() == '0') {
        digits.pop_back();
    }
    return digits;
}
// In the live image of F_m, at most one trailing zero is possible.
// Restore it iff the normalized output is not divisible by m.
static string physical_readout(string digits, int multiplier, I ticks) {
    auto first = digits.find_first_not_of('0');
    if (first == string::npos) {
        return "0";
    }
    auto last = digits.find_last_not_of('0');
    digits = digits.substr(first, last - first + 1);
    if (phase_at(ticks) != 0) {
        reverse(digits.begin(), digits.end());
    }
    if (((digits.back() - '0') % multiplier) != 0) {
        digits.push_back('0');
    }
    return digits;
}

static string physical_readout_digits(const vector<uint8_t> &digits,
                                      int multiplier, I ticks) {
    const auto first = find_if(digits.begin(), digits.end(),
                               [](uint8_t digit) { return digit != 0; });
    if (first == digits.end()) {
        return "0";
    }
    const auto last =
        find_if(digits.rbegin(), digits.rend(), [](uint8_t digit) {
            return digit != 0;
        }).base();
    string result;
    result.reserve(static_cast<size_t>(last - first) + 1);
    if (phase_at(ticks) != 0) {
        for (auto digit = last; digit != first;) {
            result.push_back(static_cast<char>('0' + *--digit));
        }
    } else {
        for (auto digit = first; digit != last; ++digit) {
            result.push_back(static_cast<char>('0' + *digit));
        }
    }
    if ((result.back() - '0') % multiplier != 0) {
        result.push_back('0');
    }
    return result;
}

struct Table {
    int side_length, multiplier_value, base;
    int W[2]{}, S[2]{}, E[2]{}, north_rank[2]{}, rad[2][2][MAX_SIDE]{};
    int tot = 0;
    std::span<const u32> tab;
    Table(int side, int multiplier)
        : side_length(side), multiplier_value(multiplier),
          base(10 / multiplier) {
        require(side_length >= 1 && side_length <= MAX_SIDE,
                "tile side must be 1..7");
        require(multiplier_value == 2 || multiplier_value == 5,
                "invalid multiplier");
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
                    10 / rad[phase_value][0][column_value];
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
            throw runtime_error("invalid diagonal boundary width");
        }
        for (int index_value = 0; index_value < side_length; index_value++) {
            out[index_value] = position_value % rd[index_value];
            position_value /= rd[index_value];
        }
    }
    int pack(const int *position_value, const int *rd) const {
        if (side_length < 1 || side_length > MAX_SIDE) {
            throw runtime_error("invalid diagonal boundary width");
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
        return u32(east_output) | (u32(north_output) << 16U);
    }
    pair<int, int> eval(int phase_value, int west, int south) const {
        if (phase_value != 0) {
            swap(west, south);
        }
        int column_value = west + (W[0] * south);
        const u32 mask = 0U - static_cast<u32>(column_value >= tot / 2);
        const u32 digit_value =
            tab[std::size_t(complement_rank(column_value, tot, mask))];
        const int first_value = complement_rank(
            static_cast<int>(digit_value & RANK_MASK), E[0], mask);
        const int north = complement_rank(static_cast<int>(digit_value >> 16U),
                                          north_rank[0], mask);
        return (phase_value != 0) ? make_pair(north, first_value)
                                  : make_pair(first_value, north);
    }
    size_t payload_bytes() const { return tab.size() * sizeof(u32); }
};

// Capacity refusal needs only the directed endpoint, not a marked parent.
// Contract the same small immutable actions with compile-time seam radices.
// In particular side seven uses 3x4 and 4x3 rectangles made from two 3x2
// and two 2x3 leaves. No table for a side-five-or-larger tile is allocated.
template <int Width, int Height, int Chart>
static u32 packed_rectangle(int west, int south) {
    using namespace spatial;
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
        const int rank = west + (100 * south);
        const bool reflected = rank >= 5000;
        const u32 value = table[std::size_t(reflected ? 9999 - rank : rank)];
        const int east_value = int(value & RANK_MASK),
                  tick_count = int(value >> 16U);
        const int first_value = reflected ? 99 - east_value : east_value,
                  second_value = reflected ? 99 - tick_count : tick_count;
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
                           int(first_value >> 16U) +
                               (north_ranks * int(second_value >> 16U)));
    } else if constexpr (Height == 4 && Width < 4) {
        constexpr int ranks = rank_count(Chart, spatial::west, 2);
        const auto first_value =
            packed_rectangle<Width, 2, Chart>(west % ranks, south);
        const auto second_value = packed_rectangle<Width, 2, Chart>(
            west / ranks, int(first_value >> 16U));
        constexpr int east_ranks =
            rank_count(Chart, spatial::east, 2, Width - 1);
        return Table::code(int(first_value & RANK_MASK) +
                               (east_ranks * int(second_value & RANK_MASK)),
                           int(second_value >> 16U));
    } else {
        static_assert(Width == Height && Width >= 5 && Width <= 7);
        constexpr int low = Width / 2, high = Width - low,
                      shifted = spatial::flip_phase(Chart, low);
        constexpr int west_value = rank_count(Chart, spatial::west, low);
        constexpr int south_value = rank_count(Chart, spatial::south, low);
        const auto first_value = packed_rectangle<low, low, Chart>(
            west % west_value, south % south_value);
        const auto second_value = packed_rectangle<high, low, shifted>(
            int(first_value & RANK_MASK), south / south_value);
        const auto third_value = packed_rectangle<low, high, shifted>(
            west / west_value, int(first_value >> 16U));
        const auto digit_value = packed_rectangle<high, high, Chart>(
            int(third_value & RANK_MASK), int(second_value >> 16U));
        constexpr int east_value =
            rank_count(Chart, spatial::east, low, Width - 1);
        constexpr int tick_count =
            rank_count(Chart, spatial::north, low, Height - 1);
        return Table::code(int(second_value & RANK_MASK) +
                               (east_value * int(digit_value & RANK_MASK)),
                           int(third_value >> 16U) +
                               (tick_count * int(digit_value >> 16U)));
    }
}

template <int Side>
static u32 packed_square_chart(int chart, int west, int south) {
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
u32 packed_square_response(int side, int multiplier, int phase, int west,
                           int south) {
    const int chart = (multiplier == 5 ? 2 : 0) + phase;
    switch (side) {
    case 4:
        return packed_square_chart<4>(chart, west, south);
    case 5:
        return packed_square_chart<5>(chart, west, south);
    case 6:
        return packed_square_chart<6>(chart, west, south);
    case 7:
        return packed_square_chart<7>(chart, west, south);
    default:
        throw std::logic_error("invalid packed macro leaf");
    }
}

// The four frontier arrays represent adjacent diagonal tile boundaries.
static void full_wave(const Table &tile_value, int phase_value, int lo, int hi,
                      const int *west, const int *south, int *east,
                      int *north) {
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
            tile_value.tab[static_cast<size_t>(vgetq_lane_s32(index, 0))],
            tile_value.tab[static_cast<size_t>(vgetq_lane_s32(index, 1))],
            tile_value.tab[static_cast<size_t>(vgetq_lane_s32(index, 2))],
            tile_value.tab[static_cast<size_t>(vgetq_lane_s32(index, 3))],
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
        auto first_value = tile_value.eval(phase_value, west[offset_value],
                                           south[offset_value]);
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

    std::size_t phase(std::size_t region_value, I tick, I column) const {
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
    int digit(std::size_t region_value, I tick, I column) const {
        const auto &graph = graph_for(region_value);
        const auto even = tick - phase_at(tick);
        const auto mark = graph.template joint<M>(
            std::size_t(even / 2), phase(region_value, even, column));
        if (tick == even) {
            return mark.digit;
        }
        return M * (mark.digit % (10 / M)) + mark.right % M;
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
        const auto phase_value = graph.states.front().word.size(),
                   third_value = graph.states.size();
        const auto pairs = std::size_t(tick / 2);
        const auto offset_value = pairs % third_value;
        const auto &state = graph.states[offset_value];
        const auto point =
            (phase(region_value, tick - phase_at(tick), column) + state.phase +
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
        int ea[MAX_SIDE]{}, no[MAX_SIDE]{};
        auto read = [&](I at, I position_value) {
            return multiplier_ == 2
                       ? digit<2>(region_value, at, position_value)
                       : digit<5>(region_value, at, position_value);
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
    DiagonalMacros(Plan plan, I width, int multiplier_value, int side,
                   I tick_count, Stats &st)
        : plan_(std::move(plan)), width_(width), multiplier_(multiplier_value),
          side_(side) {
        faces_.resize(plan_.graphs.size());
        st.macro_bytes = 262144 + (8 * std::uint64_t(width));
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
    bool live(I z0, I tick_count, int offset_value) const {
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
                        ? digit<2>(region_value, tick_count, position_value)
                        : digit<5>(region_value, tick_count, position_value);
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
    void wave(const Table &tile_value, I z0, I tick_count, int first_value,
              int third_value, int *east, int *north, Stats &st, Leaf leaf) {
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
                int east_value = 1, code_value = 1;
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

static string wave_raw(const Table &tile_value, const string &seed,
                       I tick_count, Stats &st,
                       DiagonalMacros *macros = nullptr,
                       spatial::Bank *spatial_bank = nullptr) {
    const I source_end = static_cast<I>(seed.size()) - 1;
    const I output_end = source_end + tick_count;
    const int tile_side = tile_value.side_length;
    require(output_end <= I(numeric_limits<int>::max()) - MAX_SIDE,
            "coordinate range exceeded");
    const int qmax = int(output_end / tile_side);
    string out(size_t(output_end + 1), '0');
    if (macros != nullptr) {
        macros->publish(out, tick_count);
    }
    // E is stored shifted one position: east output at k enters west at k+1.
    vector<int> ew(std::size_t(qmax + 3), 0), sn(std::size_t(qmax + 3), 0),
        ne(std::size_t(qmax + 3), 0), nn(std::size_t(qmax + 3), 0);
    int lo = 0, hi = -1;
    I first = max<I>(0, (source_end - (2 * (static_cast<I>(tile_side) - 1)) +
                         tile_side - 1) /
                            tile_side);
    for (int candidate_value = int(first); candidate_value <= qmax;
         candidate_value++) {
        I z0 = (I(candidate_value) * tile_side) - source_end,
          z1 = z0 + (2 * (static_cast<I>(tile_side) - 1));
        int phase_value = phase_at(z0);
        bool source = z0 <= 0 && z1 >= 0;
        int active_first = lo, active_last = min(candidate_value, hi);
        if (hi < lo) {
            active_first = 0;
            active_last = -1;
        }
        if (source) {
            active_first = 0;
            active_last = candidate_value;
        }
        if (active_last < active_first) {
            continue;
        }
        // Entries outside the preceding wave's active interval are zero. Clear
        // only newly exposed frontier cells, not the whole bounding rectangle.
        if (active_first < lo || hi < lo) {
            int end = hi < lo ? active_last : min(active_last, lo - 1);
            fill(ew.begin() + active_first, ew.begin() + end + 1, 0);
            fill(sn.begin() + active_first, sn.begin() + end + 1, 0);
        }
        if (hi >= lo && active_last > hi) {
            fill(ew.begin() + max(active_first, hi + 1),
                 ew.begin() + active_last + 1, 0);
            fill(sn.begin() + max(active_first, hi + 1),
                 sn.begin() + active_last + 1, 0);
        }
        auto leaf = [&](int begin, int end) {
            if (begin > end) {
                return;
            }
            if (z0 > 0 && z1 < tick_count) {
                if (spatial_bank) {
                    for (int offset_value = begin; offset_value <= end;
                         ++offset_value) {
                        const auto response = spatial_bank->square(
                            tile_side, tile_value.multiplier_value, phase_value,
                            ew[std::size_t(offset_value)],
                            sn[std::size_t(offset_value)]);
                        ne[std::size_t(offset_value) + 1] =
                            int(response & RANK_MASK);
                        nn[std::size_t(offset_value)] = int(response >> 16U);
                    }
                } else if (tile_side > 4) {
                    for (int offset_value = begin; offset_value <= end;
                         ++offset_value) {
                        const auto [east, north] = direct_square(
                            tile_side, tile_value.multiplier_value, phase_value,
                            ew[std::size_t(offset_value)],
                            sn[std::size_t(offset_value)]);
                        ne[std::size_t(offset_value) + 1] = east;
                        nn[std::size_t(offset_value)] = north;
                    }
                } else {
                    full_wave(tile_value, phase_value, begin, end, ew.data(),
                              sn.data(), ne.data() + 1, nn.data());
                }
                st.tiles += u64(end - begin + 1);
            } else {
                for (int offset_value = begin; offset_value <= end;
                     offset_value++) {
                    I low_port = I(offset_value) * tile_side;
                    int we[MAX_SIDE]{}, row[MAX_SIDE]{}, ea[MAX_SIDE]{};
                    tile_value.unpack(ew[std::size_t(offset_value)],
                                      tile_value.rad[phase_value][0], we);
                    tile_value.unpack(sn[std::size_t(offset_value)],
                                      tile_value.rad[phase_value][1], row);
                    for (int row_value = 0; row_value < tile_side;
                         row_value++) {
                        int east_value = we[row_value];
                        for (int position_value = 0; position_value < tile_side;
                             position_value++) {
                            I column = low_port + position_value,
                              tick = z0 + position_value + row_value;
                            bool odd = phase_at(tick) != 0;
                            int digit_value = 0;
                            ++st.fringe_cells;
                            if (tick == 0) {
                                if (column <= source_end) {
                                    digit_value = seed[size_t(column)] - '0';
                                }
                            } else if (tick > 0 && tick <= tick_count) {
                                digit_value =
                                    odd ? (tile_value.multiplier_value *
                                           row[position_value]) +
                                              east_value
                                        : (tile_value.multiplier_value *
                                           east_value) +
                                              row[position_value];
                                ++st.fringe_gates;
                            }
                            if (tick == tick_count) {
                                out[size_t(column)] = char('0' + digit_value);
                            }
                            east_value = odd ? digit_value % tile_value.base
                                             : digit_value / tile_value.base;
                            row[position_value] =
                                odd ? digit_value / tile_value.base
                                    : digit_value % tile_value.base;
                        }
                        ea[row_value] = east_value;
                    }
                    int region_value = phase_at(phase_value + tile_side - 1);
                    ne[(std::size_t(offset_value) + 1)] =
                        tile_value.pack(ea, tile_value.rad[region_value][1]);
                    nn[std::size_t(offset_value)] =
                        tile_value.pack(row, tile_value.rad[region_value][0]);
                }
            }
        };
        if ((macros != nullptr) && z0 > 0) {
            macros->wave(tile_value, z0, tick_count, active_first, active_last,
                         ne.data(), nn.data(), st, leaf);
        } else {
            leaf(active_first, active_last);
        }
        ne[std::size_t(active_first)] = 0;
        nn[(std::size_t(active_last) + 1)] = 0;
        // The new wave may shrink at either edge. This is a boundary-support
        // scan, not a scan of chronological digit rows or of carry histories.
        int nl = active_first, nh = active_last + 1;
        while (nl <= nh &&
               ((macros == nullptr) ||
                !macros->live(z0 + tile_side, tick_count, nl)) &&
               ne[std::size_t(nl)] == 0 && nn[std::size_t(nl)] == 0) {
            ++nl;
        }
        while (nh >= nl &&
               ((macros == nullptr) ||
                !macros->live(z0 + tile_side, tick_count, nh)) &&
               ne[std::size_t(nh)] == 0 && nn[std::size_t(nh)] == 0) {
            --nh;
        }
        // Keep the invariant that the live interval describes incoming ranks,
        // not outgoing tile indices. The following wave can use this interval
        // exactly; its source fringe can extend it if required.
        ew.swap(ne);
        sn.swap(nn);
        lo = nl;
        hi = nh;
    }
    return out;
}

// One cell outside a certified translating or uniform interval. In the
// extreme frame the two upstream source digits are stationary, or follow
// the same three-pair uniform clock. No downstream inlet is inferred.
static char fibre_endpoint(const Table &tile_value, const string &seed,
                           RelativeRun run, I tick_count, bool moving,
                           Stats &st) {
    const I edge = moving ? run.lo - 1 : run.hi;
    int position_value = edge < 0 || edge >= static_cast<I>(seed.size())
                             ? 0
                             : seed[static_cast<size_t>(edge)] - '0';
    int active_first =
        seed[static_cast<size_t>(moving ? edge + 1 : edge - 2)] - '0';
    int tile_side =
        seed[static_cast<size_t>(moving ? edge + 2 : edge - 1)] - '0';
    const I period = run.uniform ? 3 : 1;
    const I pairs = tick_count / 2;
    const I blocks = pairs / period;
    // Every nonempty drive product maps the decimal alphabet into at most
    // two digits. On the second image the square fixes every reached digit.
    const I reduced = blocks < 2 ? blocks : 2 + (blocks % 2);
    const I steps = (reduced * period) + (pairs % period);
    st.fringe_gates +=
        static_cast<u64>(((run.uniform ? 4 : 2) * steps) + (tick_count % 2));
    for (I column_value = 0; column_value < steps; ++column_value) {
        position_value =
            moving ? relative_cell(tile_value.multiplier_value, tile_value.base,
                                   position_value, active_first, tile_side)
                   : relative_cell(tile_value.multiplier_value, tile_value.base,
                                   active_first, tile_side, position_value);
        if (run.uniform) {
            for (int physical = 0; physical < 2; ++physical) {
                active_first = (tile_value.multiplier_value *
                                (active_first % tile_value.base)) +
                               (active_first / tile_value.base);
            }
            tile_side = active_first;
        }
    }
    if ((tick_count % 2) != 0) {
        position_value = moving ? (tile_value.multiplier_value *
                                   (active_first % tile_value.base)) +
                                      (position_value / tile_value.base)
                                : (tile_value.multiplier_value *
                                   (position_value % tile_value.base)) +
                                      (tile_side / tile_value.base);
    }
    return static_cast<char>('0' + position_value);
}

static string wave_tiled(const Table &tile_value, const string &seed,
                         I tick_count, Stats &st, RelativeRun run,
                         DiagonalMacros *macros = nullptr,
                         spatial::Bank *spatial_bank = nullptr) {
    if (run.hi == run.lo) {
        return physical_readout(
            wave_raw(tile_value, seed, tick_count, st, macros, spatial_bank),
            tile_value.multiplier_value, tick_count);
    }
    // The checked source triples form a protected cone. Recompute both full
    // fringes and preserve their physical overlap with the translated center.
    const I left = run.lo + tick_count, right = run.hi;
    const bool moving = run.uniform || run.shift == 2;
    const bool stationary = run.uniform || run.shift == 0;
    const char west =
        moving ? fibre_endpoint(tile_value, seed, run, tick_count, true, st)
               : '0';
    const char east = stationary ? fibre_endpoint(tile_value, seed, run,
                                                  tick_count, false, st)
                                 : '0';
    const I start = right + static_cast<I>(stationary) - tick_count;
    const I turns = tick_count / 2;
    string out = wave_raw(tile_value,
                          seed.substr(0, size_t(left - static_cast<I>(moving))),
                          tick_count, st, nullptr, spatial_bank);
    out.resize(seed.size() + static_cast<size_t>(tick_count));
    if (run.uniform) {
        int digit = seed[size_t(run.lo)] - '0';
        // The two alternating physical gates agree on a uniform inlet.
        for (I tick = 0; tick < tick_count % 6; ++tick) {
            digit = (tile_value.multiplier_value * (digit % tile_value.base)) +
                    (digit / tile_value.base);
        }
        std::fill(out.begin() + left, out.begin() + right, char('0' + digit));
    } else {
        for (I index_value = left; index_value < right; ++index_value) {
            const I offset_value = index_value - (run.shift * turns);
            int digit = seed[size_t(offset_value)] - '0';
            if ((tick_count % 2) != 0) {
                digit =
                    (tile_value.multiplier_value * (digit % tile_value.base)) +
                    ((seed[size_t(offset_value - 1)] - '0') / tile_value.base);
            }
            out[size_t(index_value)] = char('0' + digit);
        }
    }
    if (moving) {
        out[size_t(left - 1)] = west;
    }
    if (stationary) {
        out[size_t(right)] = east;
    }
    auto tail = wave_raw(tile_value, seed.substr(size_t(start)), tick_count, st,
                         nullptr, spatial_bank);
    std::copy(tail.begin() + tick_count, tail.end(),
              out.begin() + (start + tick_count));
    return physical_readout(std::move(out), tile_value.multiplier_value,
                            tick_count);
}

// The centered action uses the reflected coordinate. Its right-zero inlet
// is the complete finite physical halo, and reversal restores the raw wave
// before the residual physical gates and ordinary normalization.
static string dense_wave(const string &seed, int multiplier, I ticks,
                         Stats &st) {
    const auto begin = Clock::now();
    const auto physical_ticks = static_cast<size_t>(ticks);
    const char *front_option =
        std::getenv("NUMBER_COMPILER_ENABLE_REV10_FRONT");
    const bool enable_front =
        front_option != nullptr && string_view(front_option) == "1";
    u64 front_table_bytes = 0;
    dense::MacroWork macro;
    optional<dense::RawDigits> powered;
    const char *macro_option = std::getenv("NUMBER_COMPILER_REV10_MACRO");
    const char *cartier_option = std::getenv("NUMBER_COMPILER_REV10_CARTIER");
    if (!enable_front && macro_option != nullptr &&
        string_view(macro_option) == "1") {
        dense::ReflectedSource reflected_source(seed);
        // Both optional receivers use the same source hint. Probe it once at
        // the scheduling boundary; each receiver still checks its own exact
        // source, port and resource guards before publishing an action.
        REV10_DISPATCH_EVENT(1);
        const bool promising =
            dense::promising_macro_source(seed, physical_ticks);
        if (promising && cartier_option != nullptr &&
            string_view(cartier_option) == "1") {
            REV10_DISPATCH_EVENT(2);
            powered = multiplier == 2
                          ? dense::try_cartier_wave_numeric<2>(
                                seed, physical_ticks, st.word_updates, macro,
                                promising, &reflected_source)
                          : dense::try_cartier_wave_numeric<5>(
                                seed, physical_ticks, st.word_updates, macro,
                                promising, &reflected_source);
        }
        if (promising && !powered) {
            REV10_DISPATCH_EVENT(3);
            powered = multiplier == 2
                          ? dense::try_macro_wave_numeric<2>(
                                seed, physical_ticks, st.word_updates, macro,
                                promising, &reflected_source)
                          : dense::try_macro_wave_numeric<5>(
                                seed, physical_ticks, st.word_updates, macro,
                                promising, &reflected_source);
        }
    }
#ifdef NUMBER_COMPILER_REV10_DISPATCH_TEST
    dispatch_test_committed = macro.committed_blocks;
    dispatch_test_resumed = macro.resumed_blocks;
    dispatch_test_source_preparations = macro.source_preparations;
    if (powered && dispatch_test_bad_coverage) {
        ++macro.committed_blocks;
    }
#endif
    require(!powered || dense::completed_raw_blocks(macro, physical_ticks),
            "incomplete native macro coverage");
    st.macro_hits = macro.hits;
    st.macro_joins = macro.joins;
    st.macro_leaves = macro.leaves;
    st.macro_skipped = macro.skipped;
    st.macro_nodes = macro.nodes;
    st.macro_actions = macro.actions;
    st.macro_bands = macro.bands;
    st.macro_refusals = macro.refusals;
    st.macro_bytes = macro.bytes;
    st.macro_reclaims = macro.reclaims;
    st.macro_hit_words = macro.hit_words;
    st.cartier_states = macro.cartier_states;
    st.cartier_cells = macro.cartier_cells;
    st.cartier_regions = macro.cartier_regions;
    st.cartier_digits = macro.cartier_digits;
    st.cartier_port_builds = macro.cartier_port_builds;
    st.cartier_band_words = macro.cartier_band_words;
    st.macro_committed_blocks = macro.committed_blocks;
    st.macro_resumed_blocks = macro.resumed_blocks;
    st.macro_numeric_materializations = macro.numeric_materializations;
    st.macro_text_publications = macro.text_publications;
    dense::RawDigits raw;
    u64 peak_digit_bytes = 0;
#ifdef NUMBER_COMPILER_REV10_DISPATCH_TEST
    dispatch_test_text_decodes = 0;
    dispatch_test_packed_fallbacks = 0;
    dispatch_test_fringe_buffers = 0;
    dispatch_test_final_encodes = 0;
#endif
    if (powered) {
        raw = std::move(*powered);
    } else {
        raw = multiplier == 2
                  ? dense::four_tick_wave_numeric<2>(
                        seed, physical_ticks, st.word_updates, st.front_columns,
                        st.front_probes, st.train_columns,
                        st.train_words_skipped, st.train_ready_lookups,
                        front_table_bytes, st.setup_ms, enable_front)
                  : dense::four_tick_wave_numeric<5>(
                        seed, physical_ticks, st.word_updates, st.front_columns,
                        st.front_probes, st.train_columns,
                        st.train_words_skipped, st.train_ready_lookups,
                        front_table_bytes, st.setup_ms, enable_front);
#ifdef NUMBER_COMPILER_REV10_DISPATCH_TEST
        ++dispatch_test_packed_fallbacks;
#endif
    }
    reverse(raw.begin(), raw.end());
    const auto prior_capacity = raw.capacity();
    raw.reserve(seed.size() + physical_ticks);
    if (raw.capacity() != prior_capacity) {
        peak_digit_bytes =
            max(peak_digit_bytes,
                static_cast<u64>(prior_capacity) + raw.capacity());
    }
    raw.resize(seed.size() + physical_ticks, 0);
    peak_digit_bytes = max(peak_digit_bytes, static_cast<u64>(raw.capacity()));
    const int base = 10 / multiplier;
    if ((ticks % 4) >= 2) {
        dense::RawDigits next(raw.size(), 0);
        peak_digit_bytes =
            max(peak_digit_bytes,
                static_cast<u64>(raw.capacity()) + next.capacity());
#ifdef NUMBER_COMPILER_REV10_DISPATCH_TEST
        ++dispatch_test_fringe_buffers;
#endif
        int previous = 0;
        for (size_t position = 0; position < raw.size(); ++position) {
            const int left_digit = position >= 2 ? raw[position - 2] : 0;
            const int center_digit = position >= 1 ? raw[position - 1] : 0;
            const int right_digit = raw[position];
            const int value = relative_cell(multiplier, base, left_digit,
                                            center_digit, right_digit);
            next[position] = static_cast<uint8_t>(
                (ticks % 2) != 0
                    ? (multiplier * (value % base)) + (previous / base)
                    : value);
            previous = value;
        }
        st.fringe_gates += static_cast<u64>(raw.size()) * 2;
        if ((ticks % 2) != 0) {
            st.fringe_gates += static_cast<u64>(raw.size());
        }
        raw.swap(next);
    } else if ((ticks % 2) != 0) {
        dense::RawDigits next(raw.size(), 0);
        peak_digit_bytes =
            max(peak_digit_bytes,
                static_cast<u64>(raw.capacity()) + next.capacity());
#ifdef NUMBER_COMPILER_REV10_DISPATCH_TEST
        ++dispatch_test_fringe_buffers;
#endif
        for (size_t position = 0; position < raw.size(); ++position) {
            const int digit = raw[position];
            const int previous = position >= 1 ? raw[position - 1] : 0;
            next[position] = static_cast<uint8_t>(
                (multiplier * (digit % base)) + (previous / base));
        }
        st.fringe_gates += static_cast<u64>(raw.size());
        raw.swap(next);
    }
#ifdef NUMBER_COMPILER_REV10_DISPATCH_TEST
    dispatch_test_final_encodes = 1;
#endif
    auto result = physical_readout_digits(raw, multiplier, ticks);
    peak_digit_bytes = max(peak_digit_bytes, static_cast<u64>(raw.capacity()) +
                                                 result.capacity());
    st.table_bytes = (static_cast<u64>(((physical_ticks / 4) + 63) / 64) *
                      sizeof(dense::State)) +
                     front_table_bytes + macro.bytes + peak_digit_bytes;
    st.eval_ms = max(0.0, ms(begin, Clock::now()) - st.setup_ms);
    return result;
}

static string diagonal(string seed, int multiplier_value, I tick_count,
                       int side, Stats &st) {
    if ((tick_count == 0) || seed == "0") {
        return seed;
    }
    auto started = Clock::now();
    seed = core(std::move(seed));
    const auto run = relative_run(seed, multiplier_value, tick_count);
    const char *dense_enabled =
        std::getenv("NUMBER_COMPILER_ENABLE_REV10_DENSE");
    // Compile source-authorized actions before opening diagonal tables.
    // Ordinary requests always run the same diagonal scheduler. The old
    // explicitly requested dense experiment remains an ablation for sources
    // outside the unified guard; it is not a competing automatic backend.
    const char *macro = std::getenv("NUMBER_COMPILER_REV10_MACRO");
    const char *cartier = std::getenv("NUMBER_COMPILER_REV10_CARTIER");
    const char *front = std::getenv("NUMBER_COMPILER_ENABLE_REV10_FRONT");
    std::unique_ptr<DiagonalMacros> macros;
    if (run.lo == run.hi && (dense_enabled == nullptr) &&
        ((macro == nullptr) || string_view(macro) == "1") &&
        ((cartier == nullptr) || string_view(cartier) == "1") &&
        ((front == nullptr) || string_view(front) != "1") &&
        tick_count >= 512 && seed.size() >= std::size_t(tick_count) * 4 &&
        dense::promising_macro_source(seed, std::size_t(tick_count))) {
        const std::string raw(seed.rbegin(), seed.rend());
        dense::MacroWork acquisition;
        auto plan = multiplier_value == 2
                        ? dense::cartier_detail::plan<2>(
                              raw, std::size_t(tick_count), acquisition)
                        : dense::cartier_detail::plan<5>(
                              raw, std::size_t(tick_count), acquisition);
        std::size_t covered = 0;
        for (const auto &region_value : plan.regions) {
            covered +=
                region_value.end - region_value.begin - std::size_t(tick_count);
        }
        if (covered >= (seed.size() + std::size_t(tick_count)) / 3) {
            st.cartier_states = acquisition.cartier_states;
            st.cartier_cells = acquisition.cartier_cells;
            macros = std::make_unique<DiagonalMacros>(
                std::move(plan), I(seed.size()), multiplier_value, side,
                tick_count, st);
            st.table_aux_bytes = st.macro_bytes;
        } else if (dense_enabled == nullptr) {
            st.cartier_states = acquisition.cartier_states;
            st.cartier_cells = acquisition.cartier_cells;
            st.macro_bytes = 262144 + (8 * seed.size());
            st.table_aux_bytes = st.macro_bytes;
            ++st.macro_refusals;
        }
    }
    if (side <= 4 && !macros && run.lo == run.hi && tick_count >= 128 &&
        tick_count <= 8192 && (dense_enabled != nullptr) &&
        string_view(dense_enabled) == "1") {
        auto result = dense_wave(seed, multiplier_value, tick_count, st);
        return result;
    }
    Table table(side, multiplier_value);
    std::unique_ptr<spatial::Bank> spatial_bank;
    // Measured cold requests favor the scalar path. Keep the spatial bank
    // available for explicitly requested experiments and retained actions.
    const char *spatial_enabled =
        std::getenv("NUMBER_COMPILER_ENABLE_REV10_SPATIAL");
    const bool use_spatial =
        spatial_enabled != nullptr && string_view(spatial_enabled) == "1";
    if (side > 4 && use_spatial) {
        spatial_bank = std::make_unique<spatial::Bank>(
            spatial::capacity(seed.size() + std::size_t(tick_count)),
            st.spatial, packed_square_response);
    }
    st.table_entries = table.tab.size();
    st.table_bytes = table.payload_bytes() + st.spatial.bytes;
    auto setup_end = Clock::now();
    st.setup_ms = ms(started, setup_end);
    auto result = wave_tiled(table, seed, tick_count, st, run, macros.get(),
                             spatial_bank.get());
    st.eval_ms += ms(setup_end, Clock::now());
    st.table_entries += st.spatial.aliases;
    return result;
}

// The receiver uses the production source admission and its marked cycle.
// Do not infer physical equality past the dependency cone, even when the
// cyclic guard itself has no first hit.
template <int M>
static optional<GuardedBandResult>
guarded_band_impl(const string &seed, u64 pairs, size_t raw_point,
                  string_view allowed) {
    constexpr auto north_rank = paired::Bank<M>::dimension;
    require(allowed.size() == 10 * north_rank * north_rank,
            "invalid joint guard mask extent");
    for (char third_value : allowed) {
        require(third_value == 0 || third_value == 1,
                "invalid joint guard bit");
    }
    const string raw(seed.rbegin(), seed.rend());
    if (raw.size() < 3 || pairs > (raw.size() - 3) / 2 ||
        raw_point >= raw.size()) {
        return nullopt;
    }
    const auto ticks = static_cast<size_t>(pairs) * 2;
    dense::MacroWork work;
    const auto plan = dense::cartier_detail::plan<M>(raw, ticks, work);
    for (const auto &region_value : plan.regions) {
        // Full marked tuple needs BOTH neighbouring source digits. The
        // left-moving cone is [raw_point-1-2*pairs, raw_point+1].
        if (raw_point < region_value.begin ||
            raw_point - region_value.begin <= ticks ||
            raw_point >= region_value.end ||
            region_value.end - raw_point <= 1) {
            continue;
        }
        const auto &issued = plan.graphs[region_value.graph].cycle;
        if (!issued.has_value()) {
            return nullopt;
        }
        const auto &graph = issued.value();
        const auto phase =
            region_value.phase +
            (raw_point - region_value.begin) % graph.states.front().word.size();
        const auto mark =
            graph.template joint<M>(static_cast<size_t>(pairs), phase);
        auto hit = graph.template first_failure<M>(
            phase, [&](paired::Joint column_value) {
                return allowed[paired::Bank<M>::label(column_value)] != 0;
            });
        const u64 first =
            hit.has_value() && hit.value() <= pairs ? hit.value() : 0;
        GuardedBandResult result{
            mark.digit, mark.left,           mark.right,    mark.emitted, first,
            first,      graph.states.size(), graph.order(), {},
        };
        result.stats.cartier_states = work.cartier_states;
        result.stats.cartier_cells = work.cartier_cells;
        result.stats.macro_bytes = 262144 + (8 * raw.size());
        return result;
    }
    return nullopt;
}

optional<GuardedBandResult> guarded_cartier_band(string seed, int multiplier,
                                                 u64 pairs, size_t raw_point,
                                                 string_view allowed) {
    require(multiplier == 2 || multiplier == 5, "invalid multiplier");
    seed = core(decimal(std::move(seed)));
    return multiplier == 2
               ? guarded_band_impl<2>(seed, pairs, raw_point, allowed)
               : guarded_band_impl<5>(seed, pairs, raw_point, allowed);
}

Result nth(string seed, int multiplier, I steps, string_view requested,
           int side) {
    require(multiplier == 2 || multiplier == 5, "invalid multiplier");
    seed = decimal(std::move(seed));
    require(steps >= 0 && steps <= 1000000000 && seed.size() <= 1000000000 &&
                steps + I(seed.size()) < numeric_limits<int>::max() - 256,
            "coordinate range exceeded");
    require(side >= 1 && side <= MAX_SIDE, "tile side must be 1..7");
    require(requested == "diagonal", "unsupported engine");
    Result result;
    result.engine = "diagonal";
    auto start = Clock::now();
    result.digits =
        diagonal(std::move(seed), multiplier, steps, side, result.stats);
    result.total_ms = ms(start, Clock::now());
    return result;
}

} // namespace rev10
