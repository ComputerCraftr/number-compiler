#include "causal_add.hpp"
#include "causal_add_core_internal.hpp"
#include "causal_add_folded_internal.hpp"
#include "joint_slab.hpp"
#include "q19_deep_tile.hpp"
#include "q19_four_tile.hpp"
#include "q19_guard98.hpp"
#include <algorithm>
#include <cstddef>
#include <cstdlib>
#include <string_view>
#include <vector>

namespace causal_add {
struct EndpointContext {
    Result &result;
    const std::vector<I> &state;
    const std::vector<I> &low;
    std::size_t width;
    int block_width;
    bool emit_digits;
};
static void decode_endpoint(EndpointContext context) {
    const auto &[result, state, low, width, block_width, emit_digits] = context;
    result.pairs.resize(width);
    if (emit_digits) {
        result.digits.assign(width, '0');
    }
    for (std::size_t index = 0; index < state.size(); ++index) {
        I code = state[index];
        I digit = emit_digits ? low[index] : 0;
        for (int digit_offset = 0; digit_offset < block_width; ++digit_offset) {
            std::size_t source_position =
                (index * std::size_t(block_width)) + std::size_t(digit_offset);
            if (source_position < width) {
                result.pairs[source_position] =
                    static_cast<Byte>(code % pair_radix);
                if (emit_digits) {
                    result.digits[width - 1 - source_position] =
                        char('0' + (digit % decimal_radix));
                }
            } else {
                {
                    require(code % pair_radix == 0 &&
                                digit % decimal_radix == 0,
                            "nonzero padding at endpoint");
                }
            }
            code /= pair_radix;
            digit /= decimal_radix;
        }
    }
    require(!emit_digits || result.digits[0] != '0',
            "noncanonical endpoint width");
    require(result.pairs.front() > 0 &&
                std::equal(result.pairs.begin(), result.pairs.end(),
                           result.pairs.rbegin()),
            "invalid endpoint symmetry");
    require(width % 2 == 0 || result.pairs[width / 2] % 2 == 0,
            "invalid endpoint center");
}
Result advance(const Word &source, AdvanceOptions options) {
    auto [steps, height, block_width, cap, emit_digits] = options;
    require(!source.empty() && source.size() <= max_field_extent &&
                steps <= max_field_extent,
            "invalid causal field extent");
    require(height >= 1 && height <= MAX_HEIGHT && block_width >= 1 &&
                block_width <= MAX_BLOCK,
            "invalid causal table shape");
    for (std::size_t index = 0; index < source.size(); ++index) {
        require(source[index] < pair_radix &&
                    source[index] == source[source.size() - 1 - index],
                "invalid symmetric pair field");
    }
    require(source.size() % 2 == 0 || source[source.size() / 2] % 2 == 0,
            "odd center coefficient");
    require(source.size() == 1 || source.front() != 0,
            "noncanonical zero exterior");
    Result result;
    result.pairs = source;
    if ((steps == 0U) || (source.size() == 1 && source[0] == 0)) {
        if (emit_digits && source.size() == 1 && source[0] == 0) {
            result.digits.push_back('0');
        }
        return result;
    }
    height = int(std::min<U>(U(height), steps));
    Budget budget{cap};
    auto levels = compile_levels(height, budget, result.work);
    auto cells = compile_cells(levels, budget, result.work);
    // Only the complete band and possible remainder table are needed.
    BlockTable main(levels[std::size_t(height)], cells[std::size_t(height)],
                    BlockShape{height, block_width}, budget, result.work);
    int remainder = int(steps % U(height));
    std::vector<BlockTable> tail;
    if (remainder != 0) {
        tail.emplace_back(
            levels[std::size_t(remainder)], cells[std::size_t(remainder)],
            BlockShape{remainder, block_width}, budget, result.work);
    }
    result.work.peak_table_bytes =
        std::max(result.work.peak_table_bytes, budget.peak);
    std::size_t width = source.size();
    std::vector<I> state(
        (width + std::size_t(block_width) - 1) / std::size_t(block_width), 0);
    std::vector<I> low;
    for (std::size_t index = 0; index < state.size(); ++index) {
        I code = 0;
        for (int digit_offset = block_width - 1; digit_offset >= 0;
             --digit_offset) {
            std::size_t source_position =
                (index * std::size_t(block_width)) + std::size_t(digit_offset);
            code = (code * pair_radix) +
                   (source_position < width ? source[source_position] : 0);
        }
        state[index] = code;
    }
    std::vector<U> addresses;
    for (U done = 0; done < steps;) {
        const auto &table = steps - done >= U(height) ? main : tail.front();
        // Active width only, with causal zero padding for possible births.
        state.resize(
            (width + std::size_t(table.h) + std::size_t(block_width) - 1) /
                std::size_t(block_width),
            0);
        width +=
            std::size_t(table.run(state, low, addresses, result.work,
                                  emit_digits && done + U(table.h) == steps));
        done += U(table.h);
        state.resize((width + std::size_t(block_width) - 1) /
                     std::size_t(block_width));
    }
    decode_endpoint({result, state, low, width, block_width, emit_digits});
    return result;
}
} // namespace causal_add

namespace causal_add {
FoldedResult advance_folded(const Word &half, FoldedOptions options) {
    auto [center, steps, cap, joint_enabled, track_width] = options;
    require(center >= -1 && center <= max_digit &&
                (!half.empty() || center >= 0) &&
                half.size() <= max_half_extent && steps <= max_folded_steps,
            "invalid folded causal extent");
    for (Byte value : half) {
        require(value < pair_radix, "invalid pair coefficient");
    }
    require(half.empty() || half.front() != 0, "noncanonical zero exterior");
    FoldedResult result;
    if (steps == 0 || (half.empty() && center == 0)) {
        result.pairs = half;
        result.center = center;
        result.work.input_width_sum = track_width ? steps : 0;
        return result;
    }
    std::vector<I> state(half.begin(), half.end());
    std::size_t count = half.size();
    std::size_t width = (2 * count) + unsigned(center >= 0);
    U done = 0;
    joint::Work joint_work;
    q19_tile::Work tile_work;
    q19_tile::deep::Stats deep_work;
    bool skip_packed_once = false;
    const char *border_setting =
        std::getenv("NUMBER_COMPILER_Q19_BORDER_MACRO");
    const bool border_enabled =
        border_setting != nullptr &&
        (std::string_view(border_setting) == "1" ||
         std::string_view(border_setting) == "all-repeats");
    const char *marker_setting =
        std::getenv("NUMBER_COMPILER_Q19_BIRTH_MARKER");
    const bool marker_enabled =
        marker_setting != nullptr && std::string_view(marker_setting) == "1";
    const bool border_audit = border_setting != nullptr &&
                              std::string_view(border_setting) == "all-repeats";
    std::size_t next_probe =
        border_audit ? audit_probe_start : frontier_probe_start;

    const auto charge_width = [&result, track_width](U initial_width,
                                                     WidthClock value) {
        const auto [clock, height] = value;
        if (!track_width) {
            return;
        }
        require(height >= 1U && (height <= 4U || height == deep_band_height) &&
                    (clock >> height) == 0U,
                "invalid physical width clock");
        U visits = U(height) * initial_width;
        for (unsigned tick = 0; tick < height; ++tick) {
            visits += U((clock >> tick) & 1U) * U(height - tick - 1U);
        }
        result.work.input_width_sum += visits;
    };
    const auto run_packed_tiles = [&](q19_tile::Field &packed, int issued_clock,
                                      U available) {
        return apply_packed(
            {
                steps,
                done,
                joint_enabled,
                border_setting,
                marker_enabled,
                border_enabled,
                next_probe,
                tile_work,
                deep_work,
                result,
            },
            packed, issued_clock, available, charge_width);
    };
    // The opt-in joint source enters one packed scheduler only when the
    // protected slab could be admitted. Its source-bound hit is evaluated
    // before opening the independent tile action on the same field.
    apply_joint(
        {
            joint_enabled,
            steps,
            count,
            state,
            center,
            joint_work,
            track_width,
            width,
            done,
            tile_work,
            skip_packed_once,
        },
        charge_width, run_packed_tiles);
    result.work.joint_bands = joint_work.bands;
    result.work.joint_columns = joint_work.columns;
    result.work.joint_probes = joint_work.probes;
    result.work.joint_collar_cells = joint_work.collar_cells;
    result.work.joint_clock_13 = joint_work.clock_13;
    result.work.joint_clock_7 = joint_work.clock_7;
    result.work.joint_clock_two_births = joint_work.clock_two_births;
    result.work.joint_clock_one_birth = joint_work.clock_one_birth;
    result.work.births += joint_work.births;
    result.work.bands += joint_work.bands;
    apply_fallback(
        {
            done,
            steps,
            cap,
            result,
            state,
            next_probe,
            border_enabled,
            border_audit,
            center,
            width,
            count,
            skip_packed_once,
            tile_work,
            track_width,
        },
        charge_width, run_packed_tiles);
    deep_work.publish(tile_work, result.work);
    result.pairs.assign(state.begin(), state.end());
    result.center = center;
    require(result.pairs.empty() ? center >= 0 : result.pairs.front() > 0,
            "invalid endpoint exterior");
    return result;
}
GuardResult guard98(const Word &interior, int returns, bool endpoint, U cap) {
    require(!interior.empty() && returns >= 0 && returns <= max_guard_returns,
            "invalid guarded return extent");
    for (Byte sum : interior) {
        require(sum < pair_radix, "invalid guard source coefficient");
    }
    guard98_detail::Guard compiler(2 * returns, endpoint, cap);
    return compiler.query(interior, 2 * returns);
}
} // namespace causal_add
