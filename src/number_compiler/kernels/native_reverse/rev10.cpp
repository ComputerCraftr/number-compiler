// Physical reverse/multiply endpoint engine (C++20).
// Diagonal boundary actions adapted from the supplied collision prototype.
// Finite Laurent support; no physical width replay or temporal carry bank.
#include "rev10.hpp"
#include "dense_digitplanes.hpp"
#include "dense_macro_action.hpp"
#include "dense_macro_bank.hpp"
#include "relative_return.hpp"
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

static constexpr array<u32, 500> side_three_table(int multiplier) {
    array<u32, 500> table{};
    const int west_ranks = multiplier == 2 ? 50 : 20;
    for (int boundary_rank = 0; boundary_rank < 500; ++boundary_rank) {
        const auto [east, north] =
            direct_square(3, multiplier, 0, boundary_rank % west_ranks,
                          boundary_rank / west_ranks);
        table[static_cast<size_t>(boundary_rank)] =
            static_cast<u32>(east) | (static_cast<u32>(north) << 16U);
    }
    return table;
}

// Both tables contain only source-independent actions, and the query still
// reserves and owns its copied table before the native call.
static constexpr auto SIDE_THREE_DOUBLE = side_three_table(2);
static constexpr auto SIDE_THREE_FIVE = side_three_table(5);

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

// Small rectangular children allow a four-way join at odd square sizes.
// Each parity owns its complementary inlet pairs; no source states are used.
struct Rect {
    int x, y, W[2]{}, S[2]{}, E[2]{}, N[2]{};
    vector<u32> tab[2];
    static int radix(int phase) { return phase_at(phase) != 0 ? 2 : 5; }
    static int rank_count(int width, int phase) {
        int ranks = 1;
        for (int lane = 0; lane < width; lane++) {
            ranks *= radix(phase + lane);
        }
        return ranks;
    }
    static void unpack(int rank, int width, int phase, int *boundary) {
        if (width < 0 || width > MAX_SIDE) {
            throw runtime_error("invalid rectangular boundary width");
        }
        for (int lane = 0; lane < width; lane++) {
            int radix_value = radix(phase + lane);
            boundary[lane] = rank % radix_value;
            rank /= radix_value;
        }
    }
    static int pack(int width, int phase, const int *boundary) {
        if (width < 0 || width > MAX_SIDE) {
            throw runtime_error("invalid rectangular boundary width");
        }
        int rank = 0;
        for (int lane = width - 1; lane >= 0; lane--) {
            rank = (rank * radix(phase + lane)) + boundary[lane];
        }
        return rank;
    }
    Rect(int width, int height) : x(width), y(height) {
        for (int phase = 0; phase < 2; phase++) {
            W[phase] = rank_count(y, phase);
            S[phase] = rank_count(x, 1 - phase);
            E[phase] = rank_count(y, phase_at(phase + x));
            N[phase] = rank_count(x, phase_at(phase + y - 1));
            tab[phase].resize(std::size_t(W[phase] * S[phase] / 2));
            for (int input_rank = 0; input_rank < int(tab[phase].size());
                 input_rank++) {
                int west[MAX_SIDE], row[MAX_SIDE], east[MAX_SIDE];
                unpack(input_rank % W[phase], y, phase, west);
                unpack(input_rank / W[phase], x, 1 - phase, row);
                for (int row_index = 0; row_index < y; row_index++) {
                    int carry = west[row_index];
                    for (int column_index = 0; column_index < x;
                         column_index++) {
                        bool odd =
                            phase_at(phase + column_index + row_index) != 0;
                        int combined = odd ? (2 * row[column_index]) + carry
                                           : (2 * carry) + row[column_index];
                        carry = odd ? combined % 5 : combined / 5;
                        row[column_index] = odd ? combined / 5 : combined % 5;
                    }
                    east[row_index] = carry;
                }
                tab[phase][std::size_t(input_rank)] =
                    u32(pack(y, phase_at(phase + x), east)) |
                    (u32(pack(x, phase_at(phase + y - 1), row)) << 16U);
            }
        }
    }
    pair<int, int> eval(int phase, int west, int south) const {
        int rank = west + (W[phase] * south), total = W[phase] * S[phase];
        bool reflected = rank >= total / 2;
        rank = reflected ? total - 1 - rank : rank;
        u32 encoded = tab[phase][std::size_t(rank)];
        int east = static_cast<int>(encoded & RANK_MASK),
            north = static_cast<int>(encoded >> 16U);
        return reflected ? make_pair(E[phase] - 1 - east, N[phase] - 1 - north)
                         : make_pair(east, north);
    }
};

struct Table {
    int b, m, base;
    int W[2]{}, S[2]{}, E[2]{}, N[2]{}, rad[2][2][MAX_SIDE]{};
    int tot = 0;
    vector<u32> tab;
    Table(int side, int multiplier)
        : b(side), m(multiplier), base(10 / multiplier) {
        require(b >= 1 && b <= MAX_SIDE, "tile side must be 1..7");
        require(m == 2 || m == 5, "invalid multiplier");
        for (int phase = 0; phase < 2; phase++) {
            W[phase] = S[phase] = E[phase] = N[phase] = 1;
            for (int lane = 0; lane < b; lane++) {
                rad[phase][0][lane] = (phase_at(phase + lane) != 0) ? m : base;
                rad[phase][1][lane] = 10 / rad[phase][0][lane];
                W[phase] *= rad[phase][0][lane];
                S[phase] *= rad[phase][1][lane];
            }
        }
        for (int phase = 0; phase < 2; phase++) {
            for (int lane = 0; lane < b; lane++) {
                E[phase] *= rad[phase_at(phase + b - 1)][1][lane];
                N[phase] *= rad[phase_at(phase + b - 1)][0][lane];
            }
        }
        tot = W[0] * S[0];
        if (b <= 4) {
            tab.resize(std::size_t(tot / 2));
        }
    }
    void unpack(int rank, const int *rd, int *out) const {
        if (b < 1 || b > MAX_SIDE) {
            throw runtime_error("invalid diagonal boundary width");
        }
        for (int lane = 0; lane < b; lane++) {
            out[lane] = rank % rd[lane];
            rank /= rd[lane];
        }
    }
    int pack(const int *boundary, const int *rd) const {
        if (b < 1 || b > MAX_SIDE) {
            throw runtime_error("invalid diagonal boundary width");
        }
        int rank = 0;
        for (int lane = b - 1; lane >= 0; lane--) {
            rank = (rank * rd[lane]) + boundary[lane];
        }
        return rank;
    }
    static u32 code(int east, int north) {
        return u32(east) | (u32(north) << 16U);
    }
    pair<int, int> eval(int phase, int west, int south) const {
        if (tab.empty()) {
            return direct_square(b, m, phase, west, south);
        }
        if (phase != 0) {
            swap(west, south);
        }
        int rank = west + (W[0] * south);
        const u32 mask = 0U - static_cast<u32>(rank >= tot / 2);
        const u32 encoded = tab[std::size_t(complement_rank(rank, tot, mask))];
        const int east =
            complement_rank(static_cast<int>(encoded & RANK_MASK), E[0], mask);
        const int north =
            complement_rank(static_cast<int>(encoded >> 16U), N[0], mask);
        return (phase != 0) ? make_pair(north, east) : make_pair(east, north);
    }
    pair<int, int> direct(int phase, int west, int south) const {
        return direct_square(b, m, phase, west, south);
    }
    void store(int rank, int east, int north) {
        tab[std::size_t(rank)] = code(east, north);
    }
    size_t payload_bytes() const { return tab.size() * sizeof(u32); }
    static Table side_three(int multiplier) {
        Table table(3, multiplier);
        const auto &precomputed =
            multiplier == 2 ? SIDE_THREE_DOUBLE : SIDE_THREE_FIVE;
        std::copy(precomputed.begin(), precomputed.end(), table.tab.begin());
        return table;
    }
    static Table forward(int side) {
        require(side >= 1 && side <= MAX_SIDE,
                "invalid diagonal boundary width");
        if (side == 3) {
            return side_three(2);
        }
        int base_side = side;
        while (base_side % 2 == 0) {
            base_side /= 2;
        }
        Table current(base_side, 2);
        if (base_side > 1) {
            int low_side = base_side / 2, high_side = base_side - low_side,
                split_phase = phase_at(low_side);
            Rect sw(low_side, low_side), se(high_side, low_side),
                nw(low_side, high_side), ne(high_side, high_side);
            for (int rank = 0; rank < current.tot / 2; rank++) {
                int west = rank % current.W[0], south = rank / current.W[0];
                auto lower_left = sw.eval(0, west % sw.W[0], south % sw.S[0]);
                auto lower_right =
                    se.eval(split_phase, lower_left.first, south / sw.S[0]);
                auto upper_left =
                    nw.eval(split_phase, west / sw.W[0], lower_left.second);
                auto upper_right =
                    ne.eval(0, upper_left.first, lower_right.second);
                current.store(rank,
                              lower_right.first +
                                  (se.E[split_phase] * upper_right.first),
                              upper_left.second +
                                  (nw.N[split_phase] * upper_right.second));
            }
        } else {
            for (int rank = 0; rank < current.tot / 2; rank++) {
                auto [east, north] =
                    current.direct(0, rank % current.W[0], rank / current.W[0]);
                current.store(rank, east, north);
            }
        }
        for (int next_side = base_side * 2; next_side <= side; next_side *= 2) {
            Table next(next_side, 2);
            int split_phase = phase_at(current.b);
            for (int rank = 0; rank < next.tot / 2; rank++) {
                int west = rank % next.W[0], south = rank / next.W[0];
                auto sw =
                    current.eval(0, west % current.W[0], south % current.S[0]);
                auto se =
                    current.eval(split_phase, sw.first, south / current.S[0]);
                auto nw =
                    current.eval(split_phase, west / current.W[0], sw.second);
                auto ne = current.eval(0, nw.first, se.second);
                next.store(rank, se.first + (current.E[split_phase] * ne.first),
                           nw.second + (current.N[split_phase] * ne.second));
            }
            current = std::move(next);
        }
        return current;
    }
    // Rotate by 180 degrees, invert each gate: Q5 with swapped lane types
    // is Q2^{-1}. The edge symbols must be reversed, not just the ranks
    // swapped.
    vector<int> reversal_map(int len, const int *rd) const {
        vector<int> ranks(std::size_t(len), 0);
        int boundary[MAX_SIDE];
        for (int rank = 0; rank < len; rank++) {
            unpack(rank, rd, boundary);
            int reversed = 0;
            for (int lane = 0; lane < b; lane++) {
                reversed = (reversed * rd[lane]) + boundary[lane];
            }
            ranks[std::size_t(rank)] = reversed;
        }
        return ranks;
    }
    Table inverse5() const {
        require(m == 2, "inverse5 requires doubling table");
        Table inverse(b, 5);
        int phase = phase_at(b - 1);
        auto rw = reversal_map(W[0], rad[0][0]),
             rs = reversal_map(S[0], rad[0][1]);
        auto re = reversal_map(E[0], rad[phase][1]),
             rn = reversal_map(N[0], rad[phase][0]);
        require(inverse.W[0] == E[0] && inverse.S[0] == N[0] &&
                    inverse.E[0] == W[0] && inverse.N[0] == S[0],
                "inverse radix mismatch");
        for (int rank = 0; rank < tot / 2; rank++) {
            auto outlet = make_pair(int(tab[std::size_t(rank)] & RANK_MASK),
                                    int(tab[std::size_t(rank)] >> 16U));
            int inverse_rank = re[std::size_t(outlet.first)] +
                               (inverse.W[0] * rn[std::size_t(outlet.second)]);
            int east = rw[std::size_t(rank % W[0])],
                north = rs[std::size_t(rank / W[0])];
            if (inverse_rank >= tot / 2) {
                inverse_rank = tot - 1 - inverse_rank;
                east = inverse.E[0] - 1 - east;
                north = inverse.N[0] - 1 - north;
            }
            inverse.store(inverse_rank, east, north);
        }
        return inverse;
    }
};

// The four frontier arrays represent adjacent diagonal tile boundaries.
static void full_wave(const Table &table, int phase, int lo, int hi,
                      const int *west, const int *south, int *east,
                      int *north) {
    int tile = lo;
#ifdef __ARM_NEON
    // Transposition exchanges both inputs and both outputs. Each stored rank
    // fits its own 16-bit field, so packed complement has no cross-field
    // borrow.
    const int *first = phase == 0 ? west : south;
    const int *second = phase == 0 ? south : west;
    int *low = phase == 0 ? east : north;
    int *high = phase == 0 ? north : east;
    const auto last = vdupq_n_s32(table.tot - 1);
    const auto top = vdupq_n_u32(Table::code(table.E[0] - 1, table.N[0] - 1));
    for (; !table.tab.empty() && tile <= hi - 3; tile += 4) {
        const auto rank = vmlaq_n_s32(vld1q_s32(first + tile),
                                      vld1q_s32(second + tile), table.W[0]);
        const auto reflected = vsubq_s32(last, rank);
        const auto index = vminq_s32(rank, reflected);
        const uint32x4_t entries = {
            table.tab[static_cast<size_t>(vgetq_lane_s32(index, 0))],
            table.tab[static_cast<size_t>(vgetq_lane_s32(index, 1))],
            table.tab[static_cast<size_t>(vgetq_lane_s32(index, 2))],
            table.tab[static_cast<size_t>(vgetq_lane_s32(index, 3))],
        };
        const auto response = vbslq_u32(vcgtq_s32(rank, reflected),
                                        vsubq_u32(top, entries), entries);
        vst1q_s32(low + tile, vreinterpretq_s32_u32(
                                  vandq_u32(response, vdupq_n_u32(RANK_MASK))));
        vst1q_s32(high + tile,
                  vreinterpretq_s32_u32(vshrq_n_u32(response, 16)));
    }
#endif
    for (; tile <= hi; tile++) {
        auto outlet = table.eval(phase, west[tile], south[tile]);
        east[tile] = outlet.first;
        north[tile] = outlet.second;
    }
}
static string wave_raw(const Table &table, const string &seed, I ticks,
                       Stats &st) {
    const I source_end = static_cast<I>(seed.size()) - 1;
    const I output_end = source_end + ticks;
    const int side = table.b;
    require(output_end <= I(numeric_limits<int>::max()) - MAX_SIDE,
            "coordinate range exceeded");
    const int qmax = int(output_end / side);
    string out(size_t(output_end + 1), '0');
    // E is stored shifted one position: east output at k enters west at k+1.
    vector<int> ew(std::size_t(qmax + 3), 0), sn(std::size_t(qmax + 3), 0),
        ne(std::size_t(qmax + 3), 0), nn(std::size_t(qmax + 3), 0);
    int lo = 0, hi = -1;
    I first = max<I>(
        0, (source_end - (2 * (static_cast<I>(side) - 1)) + side - 1) / side);
    for (int diagonal = int(first); diagonal <= qmax; diagonal++) {
        I z0 = (I(diagonal) * side) - source_end,
          z1 = z0 + (2 * (static_cast<I>(side) - 1));
        int phase = phase_at(z0);
        bool source = z0 <= 0 && z1 >= 0;
        int active_first = lo, active_last = min(diagonal, hi);
        if (hi < lo) {
            active_first = 0;
            active_last = -1;
        }
        if (source) {
            active_first = 0;
            active_last = diagonal;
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
        if (z0 > 0 && z1 < ticks) {
            full_wave(table, phase, active_first, active_last, ew.data(),
                      sn.data(), ne.data() + 1, nn.data());
            st.tiles += u64(active_last - active_first + 1);
        } else {
            {
                for (int tile = active_first; tile <= active_last; tile++) {
                    I tile_column = I(tile) * side;
                    int we[MAX_SIDE], row[MAX_SIDE], ea[MAX_SIDE];
                    table.unpack(ew[std::size_t(tile)], table.rad[phase][0],
                                 we);
                    table.unpack(sn[std::size_t(tile)], table.rad[phase][1],
                                 row);
                    for (int row_index = 0; row_index < side; row_index++) {
                        int carry = we[row_index];
                        for (int column_index = 0; column_index < side;
                             column_index++) {
                            I column = tile_column + column_index,
                              tick = z0 + column_index + row_index;
                            bool odd = phase_at(tick) != 0;
                            int digit = 0;
                            ++st.fringe_cells;
                            if (tick == 0) {
                                if (column <= source_end) {
                                    digit = seed[size_t(column)] - '0';
                                }
                            } else if (tick > 0 && tick <= ticks) {
                                digit =
                                    odd ? (table.m * row[column_index]) + carry
                                        : (table.m * carry) + row[column_index];
                                ++st.fringe_gates;
                            }
                            if (tick == ticks) {
                                out[size_t(column)] = char('0' + digit);
                            }
                            carry =
                                odd ? digit % table.base : digit / table.base;
                            row[column_index] =
                                odd ? digit / table.base : digit % table.base;
                        }
                        ea[row_index] = carry;
                    }
                    int output_phase = phase_at(phase + side - 1);
                    ne[(std::size_t(tile) + 1)] =
                        table.pack(ea, table.rad[output_phase][1]);
                    nn[std::size_t(tile)] =
                        table.pack(row, table.rad[output_phase][0]);
                }
            }
        }
        ne[std::size_t(active_first)] = 0;
        nn[(std::size_t(active_last) + 1)] = 0;
        // The new wave may shrink at either edge. This is a boundary-support
        // scan, not a scan of chronological digit rows or of carry histories.
        int nl = active_first, nh = active_last + 1;
        while (nl <= nh && ne[std::size_t(nl)] == 0 &&
               nn[std::size_t(nl)] == 0) {
            ++nl;
        }
        while (nh >= nl && ne[std::size_t(nh)] == 0 &&
               nn[std::size_t(nh)] == 0) {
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
static char fibre_endpoint(const Table &table, const string &seed,
                           RelativeRun run, I ticks, bool moving, Stats &st) {
    const I edge = moving ? run.lo - 1 : run.hi;
    int current = edge < 0 || edge >= static_cast<I>(seed.size())
                      ? 0
                      : seed[static_cast<size_t>(edge)] - '0';
    int near_digit =
        seed[static_cast<size_t>(moving ? edge + 1 : edge - 2)] - '0';
    int far_digit =
        seed[static_cast<size_t>(moving ? edge + 2 : edge - 1)] - '0';
    const I period = run.uniform ? 3 : 1;
    const I pairs = ticks / 2;
    const I blocks = pairs / period;
    // Every nonempty drive product maps the decimal alphabet into at most
    // two digits. On the second image the square fixes every reached digit.
    const I reduced = blocks < 2 ? blocks : 2 + (blocks % 2);
    const I steps = (reduced * period) + (pairs % period);
    st.fringe_gates +=
        static_cast<u64>(((run.uniform ? 4 : 2) * steps) + (ticks % 2));
    for (I step = 0; step < steps; ++step) {
        current = moving ? relative_cell(table.m, table.base, current,
                                         near_digit, far_digit)
                         : relative_cell(table.m, table.base, near_digit,
                                         far_digit, current);
        if (run.uniform) {
            for (int physical = 0; physical < 2; ++physical) {
                near_digit = (table.m * (near_digit % table.base)) +
                             (near_digit / table.base);
            }
            far_digit = near_digit;
        }
    }
    if ((ticks % 2) != 0) {
        current =
            moving
                ? (table.m * (near_digit % table.base)) + (current / table.base)
                : (table.m * (current % table.base)) + (far_digit / table.base);
    }
    return static_cast<char>('0' + current);
}

static string wave_tiled(const Table &table, const string &seed, I ticks,
                         Stats &st, RelativeRun run) {
    if (run.hi == run.lo) {
        return physical_readout(wave_raw(table, seed, ticks, st), table.m,
                                ticks);
    }
    // The checked source triples form a protected cone. Recompute both full
    // fringes and preserve their physical overlap with the translated center.
    const I left = run.lo + ticks, right = run.hi;
    const bool moving = run.uniform || run.shift == 2;
    const bool stationary = run.uniform || run.shift == 0;
    const char west =
        moving ? fibre_endpoint(table, seed, run, ticks, true, st) : '0';
    const char east =
        stationary ? fibre_endpoint(table, seed, run, ticks, false, st) : '0';
    const I start = right + static_cast<I>(stationary) - ticks;
    const I turns = ticks / 2;
    string out =
        wave_raw(table, seed.substr(0, size_t(left - static_cast<I>(moving))),
                 ticks, st);
    out.resize(seed.size() + static_cast<size_t>(ticks));
    if (run.uniform) {
        int digit = seed[size_t(run.lo)] - '0';
        // The two alternating physical gates agree on a uniform inlet.
        for (I tick = 0; tick < ticks % 6; ++tick) {
            digit = (table.m * (digit % table.base)) + (digit / table.base);
        }
        std::fill(out.begin() + left, out.begin() + right, char('0' + digit));
    } else {
        for (I column = left; column < right; ++column) {
            const I source_column = column - (run.shift * turns);
            int digit = seed[size_t(source_column)] - '0';
            if ((ticks % 2) != 0) {
                digit = (table.m * (digit % table.base)) +
                        ((seed[size_t(source_column - 1)] - '0') / table.base);
            }
            out[size_t(column)] = char('0' + digit);
        }
    }
    if (moving) {
        out[size_t(left - 1)] = west;
    }
    if (stationary) {
        out[size_t(right)] = east;
    }
    auto tail = wave_raw(table, seed.substr(size_t(start)), ticks, st);
    std::copy(tail.begin() + ticks, tail.end(), out.begin() + (start + ticks));
    return physical_readout(std::move(out), table.m, ticks);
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

static string diagonal(string seed, int multiplier, I ticks, int side,
                       Stats &st) {
    if ((ticks == 0) || seed == "0") {
        return seed;
    }
    auto start = Clock::now();
    seed = core(std::move(seed));
    const auto run = relative_run(seed, multiplier, ticks);
    const char *dense_enabled =
        std::getenv("NUMBER_COMPILER_ENABLE_REV10_DENSE");
    if (side <= 4 && dense_enabled != nullptr &&
        string_view(dense_enabled) == "1" && ticks >= 128 && ticks <= 8192 &&
        run.lo == run.hi) {
        return dense_wave(seed, multiplier, ticks, st);
    }
    const auto build_table = [side, multiplier] {
        if (side > 4) {
            return Table(side, multiplier);
        }
        return multiplier == 5 && side == 3 ? Table::side_three(5)
                                            : Table::forward(side);
    };
    Table forward = build_table();
    st.table_entries = std::uint64_t(forward.tab.size());
    if (multiplier == 5 && side != 3 && side <= 4) {
        auto inv = forward.inverse5();
        st.table_entries += std::uint64_t(inv.tot / 2);
        vector<u32>().swap(forward.tab);
        st.table_bytes = inv.payload_bytes();
        auto ready = Clock::now();
        st.setup_ms = ms(start, ready);
        auto result = wave_tiled(inv, seed, ticks, st, run);
        st.eval_ms = ms(ready, Clock::now());
        return result;
    }
    st.table_bytes = forward.payload_bytes();
    auto ready = Clock::now();
    st.setup_ms = ms(start, ready);
    auto result = wave_tiled(forward, seed, ticks, st, run);
    st.eval_ms = ms(ready, Clock::now());
    return result;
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
