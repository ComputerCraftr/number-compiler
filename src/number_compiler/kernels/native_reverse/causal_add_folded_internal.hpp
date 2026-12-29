#ifndef NUMBER_COMPILER_CAUSAL_ADD_FOLDED_INTERNAL_HPP
#define NUMBER_COMPILER_CAUSAL_ADD_FOLDED_INTERNAL_HPP

#include "causal_add.hpp"
#include "causal_add_core_internal.hpp"
#include "joint_slab.hpp"
#include "q19_border_frontier.hpp"
#include "q19_border_leaves.hpp"
#include "q19_deep_tile.hpp"
#include "q19_four_tile.hpp"
#include <algorithm>
#include <bit>
#include <cstddef>
#include <limits>
#include <utility>
#include <vector>

// Private folded action and source-bound scheduling helpers.
namespace causal_add {
struct WidthClock {
    unsigned clock;
    unsigned height;
};
struct FrontierContext {
    std::vector<I> &state;
    std::size_t &next_probe;
    bool border_enabled;
    bool border_audit;
    U cap;
    Budget &budget;
    int &center;
    U &done;
    U steps;
    std::size_t &width;
    std::size_t &count;
    FoldedResult &result;
};
template <typename Charge>
void apply_frontier(FrontierContext context, Charge &charge_width) {
    auto &[state, next_probe, border_enabled, border_audit, cap, budget, center,
           done, steps, width, count, result] = context;
    if (!border_enabled || state.size() < next_probe) {
        return;
    }
    next_probe = std::bit_ceil(state.size() + 1);
    border::Work bw;
    const auto read = [&state](std::size_t index) { return state[index]; };
    // Count source admission reads (including rejected probes).
    // The guard must inspect actual source symbols, not just
    // the shape of a repeated digit word.
    const unsigned period = border_audit ? 0U
                                         : border::uniformizing(
                                               [&](std::size_t index) {
                                                   ++bw.admission_columns;
                                                   return read(index);
                                               },
                                               state.size());
    const bool eligible = border_audit || period != 0;
    try {
        if (!eligible) {
            throw border::Refused{};
        }
        border::Bank frontier(cap - budget.held, bw, center);
        bool admitted;
        if (period != 0U) {
            frontier.admit_period(read, {state.size(), period});
            admitted = true;
        } else {
            admitted = frontier.admit(read, state.size());
        }
        if (admitted) {
            try {
                while (done + bw.steps < steps) {
                    const auto prior_births = bw.births;
                    const auto prior_width = width + prior_births;
                    try {
                        frontier.step();
                    } catch (const border::Refused &) {
                        // One live-root reclamation, followed by
                        // a retry of this exact pending action.
                        // If it still cannot fit, use the existing
                        // exact fallback from the committed root.
                        frontier.reclaim();
                        frontier.step();
                    }
                    charge_width(prior_width,
                                 {unsigned(bw.births - prior_births), 1});
                }
            } catch (const border::Refused &) {
                // The last committed root remains exact. Release
                // the request-local bank before opening fallback.
                next_probe = std::numeric_limits<std::size_t>::max();
            }
            if (bw.steps != 0U) {
                state.clear();
                frontier.output([&state](unsigned coefficient) {
                    state.push_back(I(coefficient));
                });
                center = frontier.center;
                count = state.size();
                width = (2 * count) + unsigned(center >= 0);
                done += bw.steps;
                result.work.births += bw.births;
                result.work.bands += bw.steps;
            }
        }
    } catch (const border::Refused &) {
        if (eligible) {
            next_probe = std::numeric_limits<std::size_t>::max();
        }
    }
    ++result.work.frontier_probes;
    result.work.frontier_steps += bw.steps;
    result.work.frontier_hits += bw.hits;
    result.work.frontier_joins += bw.joins;
    result.work.frontier_leaves += bw.leaves;
    result.work.frontier_skipped_columns += bw.skipped_columns;
    result.work.frontier_nodes += bw.nodes;
    result.work.frontier_admission_columns += bw.admission_columns;
    result.work.frontier_reclaims += bw.reclaims;
    result.work.frontier_marker_runs += bw.marker_runs;
    result.work.frontier_peak_bytes =
        std::max(result.work.frontier_peak_bytes, bw.peak_bytes);
    result.work.peak_table_bytes =
        std::max(result.work.peak_table_bytes, budget.held + bw.peak_bytes);
}
struct JointContext {
    bool joint_enabled;
    U steps;
    std::size_t &count;
    std::vector<I> &state;
    int &center;
    joint::Work &joint_work;
    bool track_width;
    std::size_t &width;
    U &done;
    q19_tile::Work &tile_work;
    bool &skip_packed_once;
};
template <typename Charge, typename Packed>
void apply_joint(JointContext context, Charge &charge_width,
                 Packed &run_packed_tiles) {
    auto &[joint_enabled, steps, count, state, center, joint_work, track_width,
           width, done, tile_work, skip_packed_once] = context;
    unsigned first_joint_clock = 0;
    if (!joint_enabled || steps < 4U || count < packed_word_bits ||
        state.front() < max_digit_u ||
        !joint::apply(state, center, joint_work,
                      track_width ? &first_joint_clock : nullptr)) {
        return;
    }
    const U source_width = width;
    width = U(2U * state.size()) + U(center >= 0);
    if (track_width) {
        require(width == source_width +
                             static_cast<U>(std::popcount(first_joint_clock)),
                "joint width clock disagrees with endpoint");
    }
    charge_width(source_width, {first_joint_clock, 4});
    done = 4U;
    count = state.size();
    if (steps - done >= 4U) {
        auto packed = q19_tile::pack(width, state, center, tile_work);
        // A four-tick joint band adds at most four physical digits.
        while (steps - done >= 4U) {
            const U output_words = U(((packed.width + 5U) / 2U) + 63U) / 64U;
            tile_work.peak_bytes =
                std::max(tile_work.peak_bytes,
                         (U(packed.words.capacity()) + output_words) *
                             sizeof(q19_tile::Planes));
            const U previous_width = packed.width;
            unsigned clock = 0;
            if (!joint::apply(packed, center, joint_work,
                              track_width ? &clock : nullptr)) {
                break;
            }
            if (track_width) {
                require(packed.width ==
                            previous_width +
                                static_cast<U>(std::popcount(clock)),
                        "joint width clock disagrees with endpoint");
            }
            charge_width(previous_width, {clock, 4});
            done += 4U;
        }
        // The first joint refusal ends this source's joint run. The exact
        // tile receiver can continue from its retained complete packed
        // field.
        run_packed_tiles(packed, -1, 0);
        skip_packed_once = steps - done >= 4U;
        width = packed.width;
        count = width / 2U;
        state.resize(count);
        for (std::size_t index = 0; index < count; ++index) {
            state[index] = packed.get(index);
        }
        center = -1;
        if ((width & 1U) != 0U) {
            const unsigned middle = packed.get(count);
            require(middle <= max_pair_sum && (middle & 1U) == 0U,
                    "invalid packed center");
            center = int(middle / 2U);
        }
        tile_work.converted_pairs += count;
    }
}
struct FallbackPackedContext {
    bool &skip_packed_once;
    std::size_t &width;
    U steps;
    U &done;
    std::vector<I> &state;
    q19_tile::Work &tile_work;
    int &center;
    std::size_t &count;
    U cap;
    Budget &budget;
};
template <typename Packed>
bool try_fallback_packed(FallbackPackedContext context,
                         Packed &run_packed_tiles) {
    auto &[skip_packed_once, width, steps, done, state, tile_work, center,
           count, cap, budget] = context;
    const bool enough = !skip_packed_once && width >= 64U && steps - done >= 4U;
    skip_packed_once = false;
    const int issued_clock =
        enough ? q19_tile::issue_clock(
                     [&state](std::size_t index) { return state[index]; },
                     tile_work)
               : -1;
    if (enough && issued_clock < 0) {
        ++tile_work.attempts;
        ++tile_work.refused;
    }
    if (issued_clock >= 0) {
        auto packed = q19_tile::pack(width, state, center, tile_work);
        const bool admitted =
            run_packed_tiles(packed, issued_clock, cap - budget.held);
        if (admitted) {
            width = packed.width;
            count = width / 2U;
            state.resize(count);
            for (std::size_t index = 0; index < count; ++index) {
                state[index] = packed.get(index);
                require(state[index] <= max_pair_sum,
                        "invalid packed pair sum");
            }
            center = -1;
            if ((width & 1U) != 0U) {
                const unsigned middle = packed.get(count);
                require(middle <= max_pair_sum && (middle & 1U) == 0U,
                        "invalid packed center");
                center = int(middle / 2U);
            }
            tile_work.converted_pairs += count;
            if (done == steps) {
                return true;
            }
        }
    }
    return false;
}
struct FallbackContext {
    U &done;
    U steps;
    U cap;
    FoldedResult &result;
    std::vector<I> &state;
    std::size_t &next_probe;
    bool border_enabled;
    bool border_audit;
    int &center;
    std::size_t &width;
    std::size_t &count;
    bool &skip_packed_once;
    q19_tile::Work &tile_work;
    bool track_width;
};
template <typename Charge, typename Packed>
void apply_fallback(FallbackContext context, Charge &charge_width,
                    Packed &run_packed_tiles) {
    auto &[done, steps, cap, result, state, next_probe, border_enabled,
           border_audit, center, width, count, skip_packed_once, tile_work,
           track_width] = context;
    if (done >= steps) {
        return;
    }
    const int height = int(std::min<U>(2, steps - done));
    Budget budget{cap};
    std::vector<Level> levels;
    std::vector<Cells> cells;
    std::vector<Hinges> hinges;
    PairJoinBank bank;
    result.work.peak_table_bytes =
        std::max(result.work.peak_table_bytes, budget.peak);
    std::vector<U> addresses;
    std::vector<I> empty_joins;
    for (; done < steps;) {
        apply_frontier(
            {
                state,
                next_probe,
                border_enabled,
                border_audit,
                cap,
                budget,
                center,
                done,
                steps,
                width,
                count,
                result,
            },
            charge_width);
        if (done == steps) {
            break;
        }
        if (try_fallback_packed(
                {
                    skip_packed_once,
                    width,
                    steps,
                    done,
                    state,
                    tile_work,
                    center,
                    count,
                    cap,
                    budget,
                },
                run_packed_tiles)) {
            break;
        }
        if (levels.empty()) {
            levels = compile_levels(height, budget, result.work);
            cells = compile_cells(levels, budget, result.work);
            hinges = compile_hinges(levels, cells, budget, result.work);
            result.work.peak_table_bytes =
                std::max(result.work.peak_table_bytes, budget.peak);
        }
        const int action_height = int(std::min<U>(U(height), steps - done));
        if (!bank.attempted && action_height == 2 &&
            ((steps - done) / 2U) * state.size() >= PairJoinBank::min_columns) {
            bank.admit(levels[std::size_t(height)], budget, result.work);
        }
        const auto &hinge = hinges[std::size_t(action_height)];
        unsigned clock = 0;
        const Hinge close = run_folded(
            levels[std::size_t(action_height)],
            cells[std::size_t(action_height)], unsigned(action_height), state,
            center, hinge, addresses, result.work,
            action_height == height ? bank.joins : empty_joins, bank.row_ids,
            track_width ? &clock : nullptr);
        charge_width(width, {clock, unsigned(action_height)});
        const unsigned inner = unsigned(center >= 0) + close.births;
        U digits = close.digits;
        width += close.births;
        const std::size_t next_count = width / 2;
        state.resize(next_count, 0);
        U scale = (inner != 0U) ? decimal_power(inner - 1) : 1;
        for (unsigned pair_index = 0; pair_index < inner / 2; ++pair_index) {
            const int lower_digit = int(digits % 10);
            const int upper_digit = int(digits / scale);
            state[count++] = I(lower_digit + upper_digit);
            digits = (digits % scale) / decimal_radix;
            scale /= decimal_square;
        }
        center = ((inner % 2) != 0U) ? int(digits) : -1;
        require(count == next_count && center < decimal_radix,
                "invalid moving center endpoint");
        done += U(action_height);
    }
}
struct PackedContext {
    U steps;
    U &done;
    bool joint_enabled;
    const char *border_setting;
    bool marker_enabled;
    bool border_enabled;
    std::size_t &next_probe;
    q19_tile::Work &tile_work;
    q19_tile::deep::Stats &deep_work;
    FoldedResult &result;
};
template <typename Charge>
bool apply_packed(PackedContext context, q19_tile::Field &packed,
                  int issued_clock, U available, Charge &charge_width) {
    auto &[steps, done, joint_enabled, border_setting, marker_enabled,
           border_enabled, next_probe, tile_work, deep_work, result] = context;
    bool admitted = false;
    while (steps - done >= 4U) {
        q19_tile::Field next(0);
        // Explicit border modes retain their four-step reference scheduler.
        const bool probe = !joint_enabled && border_setting == nullptr &&
                           !marker_enabled && steps - done >= 16U &&
                           packed.width >= 1024U;
        int clock = probe ? q19_tile::deep::attempt({
                                packed,
                                next,
                                issued_clock,
                                available,
                                tile_work,
                                deep_work,
                            })
                          : -1;
        const unsigned height = clock < 0 ? 4U : 16U;
        const bool valid =
            clock >= 0 ||
            q19_tile::four(packed, next, tile_work, issued_clock,
                           border_enabled, marker_enabled, &clock);
        issued_clock = -1;
        const U bytes = U(packed.words.capacity() + next.words.capacity()) *
                        sizeof(q19_tile::Planes);
        tile_work.peak_bytes = std::max(tile_work.peak_bytes, bytes);
        if (!valid) {
            break;
        }
        charge_width(packed.width, {unsigned(clock), height});
        admitted = true;
        result.work.births += next.width - packed.width;
        result.work.bands += height / 4U;
        done += height;
        packed = std::move(next);
        if (border_enabled && packed.width / 2U >= next_probe) {
            break;
        }
    }
    return admitted;
}
} // namespace causal_add

#endif // NUMBER_COMPILER_CAUSAL_ADD_FOLDED_INTERNAL_HPP
