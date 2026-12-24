// Physical reverse/multiply endpoint engine (C++20).
// Diagonal boundary actions adapted from the supplied collision prototype.
// Finite Laurent support; no physical width replay or temporal carry bank.
#include "reflected_multiply_engine.hpp"
#include "clipped_reflected.hpp"
#include "dense_digitplanes.hpp"
#include "dense_macro_action.hpp"
#include "dense_macro_bank.hpp"
#include "diagonal_actions.hpp"
#include "packed_even_h.hpp"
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
namespace reflected_multiply {
using u32 = uint32_t;
using u64 = uint64_t;
using I = int64_t;
using Clock = chrono::steady_clock;

PackedEvenHBatch packed_even_h_batch(std::string_view cells, int radix,
                                     int multiplier, std::size_t steps,
                                     std::size_t max_port_events) {
    constexpr std::size_t max_cells = 32;
    constexpr std::size_t max_steps = 1024;
    constexpr std::size_t max_events = 8192;
    if (radix < 4 || radix > 16 || radix % 2 != 0 || multiplier < 2 ||
        radix % multiplier != 0 || cells.empty() || cells.size() > max_cells ||
        steps > max_steps || max_port_events > max_events) {
        throw invalid_argument("invalid packed even H geometry");
    }
    for (const char cell : cells) {
        if (static_cast<unsigned char>(cell) >= radix * radix) {
            throw invalid_argument("invalid packed even H cell");
        }
    }
    const auto events = 2 * cells.size() * steps;
    if (max_port_events != 0 && events > max_port_events) {
        throw invalid_argument("packed even H port budget exceeded");
    }
    PackedEvenHBatch result{string(cells), {}};
    string next(cells.size(), '\0');
    if (max_port_events != 0) {
        result.ports.reserve(events);
    }
    const int divisor = radix / multiplier;
    for (size_t step = 0; step < steps; ++step) {
        for (size_t index = 0; index < cells.size(); ++index) {
            const auto previous = static_cast<unsigned char>(
                result.cells[(index + cells.size() - 1) % cells.size()]);
            const auto current =
                static_cast<unsigned char>(result.cells[index]);
            const auto action =
                packed_even_h::pair(previous, current, radix, multiplier);
            next[index] = static_cast<char>(action.cell);
            if (max_port_events != 0) {
                result.ports.push_back(static_cast<char>(
                    packed_even_h::token(action.low, multiplier, divisor)));
                result.ports.push_back(static_cast<char>(
                    packed_even_h::token(action.high, multiplier, divisor)));
            }
        }
        result.cells.swap(next);
    }
    return result;
}

FiniteEvenHBatch finite_even_h_batch(std::string_view source, int radix,
                                     int multiplier, std::size_t pairs,
                                     std::size_t max_cells) {
    // Two fixed byte arrays cover the admitted state and its one-cell halo.
    // This bounds native cell scratch; Python input/output and integer storage
    // require their own source-owned reservation before a wide route can issue.
    constexpr std::size_t hard_cells = 256;
    constexpr std::size_t max_pairs = 1024;
    if ((max_cells != 32 && max_cells != hard_cells) || radix < 4 ||
        radix > 16 || radix % 2 != 0 || multiplier < 2 ||
        radix % multiplier != 0 || source.empty() ||
        source.size() > max_cells || pairs > max_pairs) {
        throw invalid_argument("invalid finite even H geometry");
    }
    for (char cell : source) {
        if (static_cast<unsigned char>(cell) >= radix * radix) {
            throw invalid_argument("invalid finite even H cell");
        }
    }
    if (static_cast<unsigned char>(source.back()) == 0 ||
        static_cast<unsigned char>(source.front()) % radix == 0) {
        throw invalid_argument(
            "finite even H needs a normalized positive chart");
    }
    array<unsigned char, hard_cells + 1> current{}, next{};
    size_t current_size = source.size();
    for (size_t pos = 0; pos < current_size; ++pos) {
        current[pos] = static_cast<unsigned char>(source[pos]);
    }
    size_t completed = 0;
    while (completed < pairs) {
        size_t end = 0;
        int previous = 0;
        for (size_t pos = 0; pos < current_size; ++pos) {
            const int cell = current[pos];
            next[end++] = static_cast<unsigned char>(
                packed_even_h::pair(previous, cell, radix, multiplier).cell);
            previous = cell;
        }
        next[end++] = static_cast<unsigned char>(
            packed_even_h::pair(previous, 0, radix, multiplier).cell);
        while (end > 0 && next[end - 1] == 0) {
            --end;
        }
        if (end == 0) {
            throw invalid_argument("finite even H produced a zero chart");
        }
        size_t begin = 0;
        while (begin < end && next[begin] == 0) {
            ++begin;
        }
        if (begin == end) {
            throw invalid_argument("finite even H lost its positive chart");
        }
        if (next[begin] % radix == 0) {
            for (size_t pos = begin; pos < end; ++pos) {
                const int high = next[pos] / radix;
                const int next_low = pos + 1 < end ? next[pos + 1] % radix : 0;
                next[pos] =
                    static_cast<unsigned char>(high + (radix * next_low));
            }
            while (end > begin && next[end - 1] == 0) {
                --end;
            }
        }
        if (end == begin) {
            throw invalid_argument("finite even H lost its positive chart");
        }
        const size_t new_size = end - begin;
        if (new_size > max_cells) {
            break;
        }
        copy(next.begin() + begin, next.begin() + end, current.begin());
        current_size = new_size;
        ++completed;
    }
    return {
        string(reinterpret_cast<const char *>(current.data()), current_size),
        completed,
    };
}

// Three mixed-radix pairs give 1,000 legal south ranks. Check both
// outgoing faces against the scalar route in small constant-evaluation batches.
template <int Multiplier, int Hundreds> constexpr bool strip_matches_scalar() {
    for (int low = 0; low < 100; ++low) {
        const int south = (100 * Hundreds) + low;
        if (direct_square(6, Multiplier, 1, 0, south, true) !=
            direct_square(6, Multiplier, 1, 0, south, false)) {
            return false;
        }
    }
    return true;
}

template <int Multiplier, int Batch>
inline constexpr bool strip_checked = strip_matches_scalar<Multiplier, Batch>();

template <int... Batches>
constexpr bool check_zero_strip(integer_sequence<int, Batches...> batches) {
    static_assert(batches.size() == 10);
    static_assert((strip_checked<2, Batches> && ...));
    static_assert((strip_checked<5, Batches> && ...));
    return true;
}
static_assert(check_zero_strip(make_integer_sequence<int, 10>{}));

ClippedReflectedResult clipped_reflected(std::string_view packed,
                                         std::size_t offset, int start,
                                         std::uint64_t cap) {
    using namespace clipped_detail;
    if (packed.size() < 217 || packed.size() > 448 || offset >= PERIOD ||
        (offset % 2) != 0 || start < 411 || start > 413 ||
        cap > (std::uint64_t{8} * 1024U * 1024U)) {
        throw std::invalid_argument("invalid clipped reflected geometry");
    }
    State state{packed};
    for (int position = 0; position < INLET; ++position) {
        if (state.digit(position) > 9) {
            throw std::invalid_argument("invalid clipped reflected digit");
        }
    }
    if (state.digit(0) == 0 || state.digit(0) >= 5) {
        throw std::invalid_argument("invalid clipped reflected initial phase");
    }
    const auto prior = (offset + PERIOD - 2) % PERIOD;
    const auto pairs = std::max(offset, prior) / 2;
    const auto required = static_cast<std::uint64_t>(pairs) * 869U;
    if (required > cap) {
        throw std::invalid_argument("clipped reflected cell budget exceeded");
    }
    const auto answer = run(state, int(offset), start);
    const auto current_units = answer.lanes[0][0];
    const auto previous_units = answer.lanes[1][0];
    const bool current_quiet = (offset % 4) == 0;
    if (answer.cells != required || current_units == 0 || previous_units == 0 ||
        (current_units < 5) != current_quiet ||
        (previous_units < 5) == current_quiet) {
        throw std::invalid_argument("clipped reflected action left its phase");
    }
    ClippedReflectedResult result;
    result.current.assign(
        reinterpret_cast<const char *>(answer.lanes[0].data() + 1),
        std::size_t(416 - start));
    result.previous.assign(
        reinterpret_cast<const char *>(answer.lanes[1].data() + 1), 3);
    result.units = current_units;
    result.previous_units = previous_units;
    result.cells = answer.cells;
    result.tiles = answer.tiles;
    result.faces = answer.faces;
    return result;
}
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
    const auto *option = std::getenv("NUMBER_COMPILER_ENABLE_ZERO_STRIP");
    const bool strip_enabled =
        tile_side == 6 && option != nullptr && string_view(option) == "1";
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
                        if (strip_enabled && phase_value == 1 &&
                            ew[std::size_t(offset_value)] == 0) {
                            const auto [east, north] = direct_square(
                                tile_side, tile_value.multiplier_value,
                                phase_value, 0, sn[std::size_t(offset_value)],
                                true);
                            ne[std::size_t(offset_value) + 1] = east;
                            nn[std::size_t(offset_value)] = north;
                            ++st.zero_strip_actions;
                            continue;
                        }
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
                        if (strip_enabled && phase_value == 1 &&
                            ew[std::size_t(offset_value)] == 0) {
                            ++st.zero_strip_actions;
                        }
                        const auto [east, north] = direct_square(
                            tile_side, tile_value.multiplier_value, phase_value,
                            ew[std::size_t(offset_value)],
                            sn[std::size_t(offset_value)], strip_enabled);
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

} // namespace reflected_multiply
