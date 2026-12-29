#ifndef NUMBER_COMPILER_Q19_DEEP_TILE_HPP
#define NUMBER_COMPILER_Q19_DEEP_TILE_HPP

#include "causal_add.hpp"
#include "q19_border_leaves.hpp"
#include "q19_four_tile.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <utility>

namespace causal_add::q19_tile::deep {
constexpr unsigned kDeepClockShift = 8U;
constexpr int kDeepShortDepth = 8;
constexpr int kDeepLongDepth = 16;
constexpr int kDeepByteDivisor = 128;
constexpr int kDeepByteRound = 127;
constexpr int kDeepWordBits = 64;
constexpr int kDeepPlaneCount = 5;
constexpr int kDeepSampleCount = 32;
constexpr int kDeepLastSample = 31;
constexpr int kDeepHashRotate = 7;
constexpr unsigned kDeepHashShiftThree = 31U;
constexpr std::uint64_t kDeepHashFactorTwo = 0x94d049bb133111ebULL;
constexpr unsigned kDeepHashShiftTwo = 27U;
constexpr std::uint64_t kDeepHashFactorOne = 0xbf58476d1ce4e5b9ULL;
constexpr unsigned kDeepHashShiftOne = 30U;
// Coordinates outside [lo,hi) have no authority at the receiving cut.
struct Key {
    Planes input;
    unsigned clock;
    std::uint8_t depth, hi, span;
    bool outer;
    bool operator==(const Key &) const = default;
};
struct Response {
    Planes output;
    int lo, hi;
};
struct Slot {
    Key key;
    Response response;
    bool used;
};
using Memo = std::array<Slot, kDeepLongDepth>;

inline Word spread(Word value) {
    value = (value ^ (value >> kDeepHashShiftOne)) * kDeepHashFactorOne;
    value = (value ^ (value >> kDeepHashShiftTwo)) * kDeepHashFactorTwo;
    return value ^ (value >> kDeepHashShiftThree);
}
inline Slot &locate(Memo &memo, const Key &key) {
    Word hash = 0;
    for (auto plane : key.input) {
        hash = std::rotl(hash, kDeepHashRotate) ^ plane;
    }
    return memo[spread(hash) % memo.size()];
}
inline Key cone(const Field &field, std::size_t start, unsigned clock,
                unsigned depth, unsigned span) {
    return {
        field.source(start),
        clock,
        std::uint8_t(depth),
        std::uint8_t(std::min<std::size_t>(kDeepWordBits, field.width - start)),
        std::uint8_t(span),
        start == 0,
    };
}
// A sample may only choose a kernel. It never authorizes an output.
inline bool repeated(const Field &field, Memo &memo) {
    const auto cores = (field.width + 31U) / 32U;
    unsigned hits = 0;
    for (unsigned column = 0; column < kDeepSampleCount; ++column) {
        const auto lo = column * cores / 32;
        const auto hi = (column + 1) * cores / 32;
        std::size_t index = 0;
        if (column == kDeepLastSample) {
            index = cores - 1;
        } else if (column != 0) {
            index = lo + (spread(field.width + column) % (hi - lo));
        }
        const auto key =
            cone(field, index < 2 ? 0 : (16 * index) - 24, 0, 16, 16);
        auto &slot = locate(memo, key);
        if (slot.used && slot.key == key) {
            ++hits;
        } else {
            slot.key = key;
            slot.used = true;
        }
    }
    for (auto &slot : memo) {
        slot.used = false;
    }
    return hits >= kDeepLongDepth;
}
inline bool long_equal(const Field &field) {
    unsigned tail = 0;
    for (std::size_t index = 0; index < field.words.size(); ++index) {
        const auto count = unsigned(
            std::min<std::size_t>(64, ((field.width + 1) / 2) - (64 * index)));
        const Word equal = border::equal(field.words[index]) & ones(count);
        if (tail + unsigned(std::countr_one(equal)) >= kDeepSampleCount) {
            return true;
        }
        auto chain = equal;
        for (unsigned shift_value = 1; shift_value <= kDeepLongDepth;
             shift_value *= 2) {
            chain &= chain >> shift_value;
        }
        if (chain != 0) {
            return true;
        }
        tail = unsigned(std::countl_one(equal << (kDeepWordBits - count)));
    }
    return false;
}
struct ClockInput {
    const Field &field;
    unsigned depth;
    int issued;
};
inline int clock_for(ClockInput input) {
    const auto &[field, depth, issued] = input;
    auto face = field.source(0);
    int lo = 0;
    int hi = kDeepWordBits;
    unsigned clock = 0;
    Work local{};
    for (unsigned offset = 0; offset < depth; offset += 4) {
        if (hi < kDeepShortDepth) {
            return -1;
        }
        const int code =
            offset == 0 && issued >= 0
                ? issued
                : issue_clock(
                      [&](std::size_t index) {
                          return border::digit(face, unsigned(index));
                      },
                      local);
        if (code < 0) {
            return -1;
        }
        clock |= unsigned(code) << offset;
        if (offset + 4 == depth) {
            break;
        }
        for (unsigned column = 0; column < 4; ++column) {
            face = advance(face, ((unsigned(code) >> column) & 1U) != 0, true,
                           lo, hi);
            if (lo >= hi) {
                return -1;
            }
        }
    }
    return int(clock);
}
inline Response evaluate(const Key &key) {
    Response answer{key.input, 0, int(key.hi)};
    for (unsigned step = 0; step < key.depth && answer.lo < answer.hi; ++step) {
        answer.output = advance(answer.output, ((key.clock >> step) & 1U) != 0,
                                key.outer, answer.lo, answer.hi);
    }
    return answer;
}
struct Stats {
    Word eight = 0, sixteen = 0, hits = 0, refusals = 0;
    void publish(const Work &tile_work, causal_add::Work &receipt) const {
        receipt.tile_attempts = tile_work.attempts;
        receipt.tile_actions = tile_work.actions;
        receipt.tile_cores = tile_work.tiles;
        receipt.tile_refusals = tile_work.refused;
        receipt.tile_converted_pairs = tile_work.converted_pairs;
        receipt.tile_peak_bytes = tile_work.peak_bytes;
        receipt.tile_edge_clocks = tile_work.edge_clocks;
        receipt.tile_macro_spans = tile_work.macro_spans;
        receipt.tile_macro_cores = tile_work.macro_cores;
        receipt.tile_macro_source_words = tile_work.macro_source_words;
        receipt.tile_marker_spans = tile_work.marker_spans;
        receipt.tile_marker_cores = tile_work.marker_cores;
        receipt.tile_eight_actions = eight;
        receipt.tile_sixteen_actions = sixteen;
        receipt.tile_sixteen_hits = hits;
        receipt.tile_deep_refusals = refusals;
    }
};
inline bool stage(const Field &input, Field &output, unsigned depth,
                  unsigned clock, Memo *memo, Work &work, Stats &stats) {
    const unsigned span = depth == 16 ? 16U : 32U;
    const unsigned halo = (64 - span) / 2;
    output = Field(input.width + unsigned(std::popcount(clock)));
    const auto half = (output.width + 1) / 2;
    for (std::size_t offset = 0; offset < half; offset += span) {
        const auto start = offset > halo ? offset - halo : 0;
        if (start >= (input.width + 1) / 2) {
            return false;
        }
        const auto local = unsigned(offset - start);
        const auto count = unsigned(std::min<std::size_t>(span, half - offset));
        const auto key = cone(input, start, clock, depth, span);
        Slot *slot = (memo != nullptr) ? &locate(*memo, key) : nullptr;
        Response response{};
        if ((slot != nullptr) && slot->used && slot->key == key) {
            response = slot->response;
            ++stats.hits;
        } else {
            response = evaluate(key);
            ++work.tiles;
            if (slot != nullptr) {
                *slot = {key, response, true};
            }
        }
        if (response.lo > int(local) || response.hi < int(local + count)) {
            return false;
        }
        for (unsigned second = 0; second < kDeepPlaneCount; ++second) {
            output.words[offset / kDeepWordBits][second] |=
                ((response.output[second] >> local) & ones(count))
                << (offset % kDeepWordBits);
        }
    }
    return true;
}
inline Word bytes(std::size_t width) {
    return ((width + kDeepByteRound) / kDeepByteDivisor) * sizeof(Planes);
}
// Start every attempt from the original source. A second eight-step
// refusal drops both scratch fields before the original four-step route.
struct AttemptInput {
    const Field &input;
    Field &published;
    int issued;
    Word cap;
    Work &work;
    Stats &stats;
};
inline int attempt(AttemptInput args) {
    const auto &[input, published, issued, cap, work, stats] = args;
    Field output(0);
    // The existing receipt counts four-tick bands even for a fused action.
    auto publish = [&](int clock) {
        work.attempts += 4;
        work.actions += 4;
        published = std::move(output);
        return clock;
    };
    const Word base =
        (input.words.capacity() * sizeof(Planes)) + bytes(input.width + 16);
    if (base + sizeof(Memo) <= cap) {
        Memo memo{};
        work.peak_bytes = std::max(work.peak_bytes, base + sizeof(Memo));
        if (repeated(input, memo) && !long_equal(input)) {
            const int clock = clock_for({input, 16, issued});
            if (clock >= 0 && stage(input, output, kDeepLongDepth,
                                    unsigned(clock), &memo, work, stats)) {
                ++stats.sixteen;
                return publish(clock);
            }
            ++stats.refusals;
            output = Field(0);
        }
    }
    const Word short_bytes = base + bytes(input.width + 8);
    if (short_bytes > cap) {
        return -1;
    }
    work.peak_bytes = std::max(work.peak_bytes, short_bytes);
    Field middle(0);
    const int low = clock_for({input, 8, issued});
    if (low >= 0 && stage(input, middle, kDeepShortDepth, unsigned(low),
                          nullptr, work, stats)) {
        const int high = clock_for({middle, 8, -1});
        if (high >= 0 && stage(middle, output, kDeepShortDepth, unsigned(high),
                               nullptr, work, stats)) {
            stats.eight += 2;
            return publish(static_cast<int>(
                static_cast<unsigned>(low) |
                (static_cast<unsigned>(high) << kDeepClockShift)));
        }
    }
    ++stats.refusals;
    output = Field(0);
    return -1;
}
} // namespace causal_add::q19_tile::deep
#endif
