#ifndef NUMBER_COMPILER_NATIVE_REVERSE_PHYSICAL_WAVE_HPP
#define NUMBER_COMPILER_NATIVE_REVERSE_PHYSICAL_WAVE_HPP

#include "diagonal_actions.hpp"
#include "reflected_multiply_engine.hpp"
#include "spatial_boundary_action.hpp"
#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <limits>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace reflected_multiply {
namespace physical_wave_detail {
struct WaveWindow {
    I z0;
    I z1;
    int phase;
};
struct WaveInterval {
    int first;
    int last;
};
struct WaveBuffers {
    std::vector<int> ew;
    std::vector<int> sn;
    std::vector<int> ne;
    std::vector<int> nn;
    explicit WaveBuffers(std::size_t size)
        : ew(size, 0), sn(size, 0), ne(size, 0), nn(size, 0) {}
};
struct FringeRow {
    I low_port;
    int row_index;
    const int *west;
    int *row;
    int *east;
};
struct WaveAction {
    const Table &tile;
    const std::string &seed;
    I ticks;
    I source_end;
    Stats &stats;
    spatial::Bank *bank;
    bool strip_enabled;
    std::string &out;
    WaveBuffers &buffers;
    WaveWindow window{};
    void spatial_leaf(WaveInterval interval) {
        for (int offset = interval.first; offset <= interval.last; ++offset) {
            const auto index = static_cast<std::size_t>(offset);
            if (strip_enabled && window.phase == 1 && buffers.ew[index] == 0) {
                const auto [east, north] =
                    direct_square({tile.side_length, tile.multiplier_value},
                                  window.phase, {0, buffers.sn[index]}, true);
                buffers.ne[index + 1] = east;
                buffers.nn[index] = north;
                ++stats.zero_strip_actions;
                continue;
            }
            const auto response = bank->square(
                tile.side_length, tile.multiplier_value, window.phase,
                buffers.ew[index], buffers.sn[index]);
            buffers.ne[index + 1] = int(response & RANK_MASK);
            buffers.nn[index] = int(response >> rank_shift);
        }
    }
    void direct_leaf(WaveInterval interval) {
        for (int offset = interval.first; offset <= interval.last; ++offset) {
            const auto index = static_cast<std::size_t>(offset);
            if (strip_enabled && window.phase == 1 && buffers.ew[index] == 0) {
                ++stats.zero_strip_actions;
            }
            const auto [east, north] = direct_square(
                {tile.side_length, tile.multiplier_value}, window.phase,
                {buffers.ew[index], buffers.sn[index]}, strip_enabled);
            buffers.ne[index + 1] = east;
            buffers.nn[index] = north;
        }
    }
    void fringe_row(FringeRow input) {
        const auto [low_port, row_index, west, row, east] = input;
        int east_value = west[row_index];
        for (int position = 0; position < tile.side_length; ++position) {
            const I column = low_port + position;
            const I tick = window.z0 + position + row_index;
            const bool odd = phase_at(tick) != 0;
            int digit = 0;
            ++stats.fringe_cells;
            if (tick == 0) {
                if (column <= source_end) {
                    digit = seed[static_cast<std::size_t>(column)] - '0';
                }
            } else if (tick > 0 && tick <= ticks) {
                digit =
                    odd ? (tile.multiplier_value * row[position]) + east_value
                        : (tile.multiplier_value * east_value) + row[position];
                ++stats.fringe_gates;
            }
            if (tick == ticks) {
                out[static_cast<std::size_t>(column)] = char('0' + digit);
            }
            east_value = odd ? digit % tile.base : digit / tile.base;
            row[position] = odd ? digit / tile.base : digit % tile.base;
        }
        east[row_index] = east_value;
    }
    void fringe_leaf(WaveInterval interval) {
        for (int offset = interval.first; offset <= interval.last; ++offset) {
            const I low_port = I(offset) * tile.side_length;
            const auto index = static_cast<std::size_t>(offset);
            int west[MAX_SIDE]{};
            int row[MAX_SIDE]{};
            int east[MAX_SIDE]{};
            tile.unpack(buffers.ew[index], tile.rad[window.phase][0], west);
            tile.unpack(buffers.sn[index], tile.rad[window.phase][1], row);
            for (int row_index = 0; row_index < tile.side_length; ++row_index) {
                fringe_row({low_port, row_index, west, row, east});
            }
            const int region = phase_at(window.phase + tile.side_length - 1);
            buffers.ne[index + 1] = tile.pack(east, tile.rad[region][1]);
            buffers.nn[index] = tile.pack(row, tile.rad[region][0]);
        }
    }
    void leaf(WaveInterval interval) {
        const auto [begin, end] = interval;
        if (begin > end) {
            return;
        }
        if (window.z0 <= 0 || window.z1 >= ticks) {
            fringe_leaf(interval);
            return;
        }
        if (bank != nullptr) {
            spatial_leaf(interval);
        } else if (tile.side_length > 4) {
            direct_leaf(interval);
        } else {
            full_wave(tile, window.phase, {begin, end}, buffers.ew.data(),
                      buffers.sn.data(), buffers.ne.data() + 1,
                      buffers.nn.data());
        }
        stats.tiles += static_cast<std::uint64_t>(end - begin + 1);
    }
};
struct WaveRunner {
    WaveAction action;
    DiagonalMacros *macros;
    WaveInterval live{0, -1};
    void clear_frontier(WaveInterval active) {
        auto &ew = action.buffers.ew;
        auto &sn = action.buffers.sn;
        if (active.first < live.first || live.last < live.first) {
            const int end = live.last < live.first
                                ? active.last
                                : std::min(active.last, live.first - 1);
            std::fill(ew.begin() + active.first, ew.begin() + end + 1, 0);
            std::fill(sn.begin() + active.first, sn.begin() + end + 1, 0);
        }
        if (live.last >= live.first && active.last > live.last) {
            std::fill(ew.begin() + std::max(active.first, live.last + 1),
                      ew.begin() + active.last + 1, 0);
            std::fill(sn.begin() + std::max(active.first, live.last + 1),
                      sn.begin() + active.last + 1, 0);
        }
    }
    bool source_live(I next_tick, int position) const {
        return macros != nullptr &&
               macros->live({next_tick, action.ticks}, position);
    }
    void trim_frontier(WaveInterval active) {
        auto &ne = action.buffers.ne;
        auto &nn = action.buffers.nn;
        ne[static_cast<std::size_t>(active.first)] = 0;
        nn[static_cast<std::size_t>(active.last) + 1] = 0;
        int first = active.first;
        int last = active.last + 1;
        const I next_tick = action.window.z0 + action.tile.side_length;
        while (first <= last && !source_live(next_tick, first) &&
               ne[static_cast<std::size_t>(first)] == 0 &&
               nn[static_cast<std::size_t>(first)] == 0) {
            ++first;
        }
        while (last >= first && !source_live(next_tick, last) &&
               ne[static_cast<std::size_t>(last)] == 0 &&
               nn[static_cast<std::size_t>(last)] == 0) {
            --last;
        }
        action.buffers.ew.swap(ne);
        action.buffers.sn.swap(nn);
        live = {first, last};
    }
    void step(int candidate) {
        const int side = action.tile.side_length;
        const I z0 = (I(candidate) * side) - action.source_end;
        const I z1 = z0 + (2 * (static_cast<I>(side) - 1));
        action.window = {z0, z1, phase_at(z0)};
        WaveInterval active{live.first, std::min(candidate, live.last)};
        if (live.last < live.first) {
            active = {0, -1};
        }
        if (z0 <= 0 && z1 >= 0) {
            active = {0, candidate};
        }
        if (active.last < active.first) {
            return;
        }
        clear_frontier(active);
        if (macros != nullptr && z0 > 0) {
            macros->wave(
                action.tile, {z0, action.ticks}, {active.first, active.last},
                action.buffers.ne.data(), action.buffers.nn.data(),
                action.stats,
                [&](int begin, int end) { action.leaf({begin, end}); });
        } else {
            action.leaf(active);
        }
        trim_frontier(active);
    }
};
} // namespace physical_wave_detail

inline std::string wave_raw(const Table &tile_value, const std::string &seed,
                            I tick_count, Stats &st,
                            DiagonalMacros *macros = nullptr,
                            spatial::Bank *spatial_bank = nullptr) {
    const I source_end = static_cast<I>(seed.size()) - 1;
    const I output_end = source_end + tick_count;
    const int tile_side = tile_value.side_length;
    if (output_end > I(std::numeric_limits<int>::max()) - MAX_SIDE) {
        throw std::runtime_error("coordinate range exceeded");
    }
    const int qmax = int(output_end / tile_side);
    const auto *option = std::getenv("NUMBER_COMPILER_ENABLE_ZERO_STRIP");
    const bool strip_enabled = tile_side == strip_rows && option != nullptr &&
                               std::string_view(option) == "1";
    std::string out(std::size_t(output_end + 1), '0');
    if (macros != nullptr) {
        macros->publish(out, tick_count);
    }
    physical_wave_detail::WaveBuffers buffers(std::size_t(qmax + 3));
    physical_wave_detail::WaveRunner runner{
        {
            tile_value,
            seed,
            tick_count,
            source_end,
            st,
            spatial_bank,
            strip_enabled,
            out,
            buffers,
            {},
        },
        macros,
        {0, -1},
    };
    const I first =
        std::max<I>(0, (source_end - (2 * (static_cast<I>(tile_side) - 1)) +
                        tile_side - 1) /
                           tile_side);
    for (int candidate = int(first); candidate <= qmax; ++candidate) {
        runner.step(candidate);
    }
    return out;
}
} // namespace reflected_multiply
#endif
