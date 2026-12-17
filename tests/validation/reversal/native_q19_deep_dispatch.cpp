// Independent folded literal and cap checks for the production Q19 receiver.
#include "causal_add.hpp"
#include "q19_deep_tile.hpp"
#include "q19_four_tile.hpp"
#include <cstddef>
#include <cstdint>
#include <exception>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

namespace qt = causal_add::q19_tile;
namespace deep = causal_add::q19_tile::deep;
using Half = std::vector<std::uint8_t>;

static std::pair<Half, int> literal(Half half, int center, int ticks) {
    for (int tick = 0; tick < ticks; ++tick) {
        Half field = half;
        if (center >= 0) {
            field.push_back(std::uint8_t(2 * center));
        }
        for (auto index = half.rbegin(); index != half.rend(); ++index) {
            field.push_back(*index);
        }
        Half digits;
        int carry = 0;
        for (auto value : field) {
            const int sum = value + carry;
            digits.push_back(std::uint8_t(sum % 10));
            carry = sum / 10;
        }
        if (carry != 0) {
            digits.push_back(std::uint8_t(carry));
        }
        Half next;
        for (std::size_t index = 0; index < digits.size() / 2; ++index) {
            next.push_back(std::uint8_t(digits[index] +
                                        digits[digits.size() - 1 - index]));
        }
        center = ((digits.size() % 2) != 0U) ? digits[digits.size() / 2] : -1;
        half = std::move(next);
    }
    return {half, center};
}

static void check(bool condition, const char *why) {
    if (!condition) {
        throw std::runtime_error(why);
    }
}

static void field_equals(const qt::Field &field,
                         const std::pair<Half, int> &want) {
    const auto &[half, center] = want;
    check(field.width == (2 * half.size()) + unsigned(center >= 0),
          "physical width");
    for (std::size_t index = 0; index < half.size(); ++index) {
        check(field.get(index) == half[index], "folded ordered digit");
    }
    if (center >= 0) {
        check(field.get(half.size()) == unsigned(2 * center), "center");
    }
}

int main() try {
    Half half;
    constexpr std::uint8_t motif[] = {14, 15, 13, 7, 5, 7, 10, 1};
    for (int index = 0; index < 640; ++index) {
        half.push_back(motif[index % 8]);
    }
    const auto want = literal(half, -1, 16);
    auto actual =
        causal_add::advance_folded(half, -1, 16, 4U << 20U, false, true);
    check(std::pair{actual.pairs, actual.center} == want,
          "installed dispatch output");
    check(actual.work.tile_sixteen_actions > 0 &&
              actual.work.tile_sixteen_hits > 0,
          "whole source never used the 16-step action");
    std::vector<std::uint32_t> input(half.begin(), half.end());
    qt::Work packing{};
    const qt::Field field = qt::pack(2 * half.size(), input, -1, packing);
    const auto base = (field.words.capacity() * sizeof(qt::Planes)) +
                      deep::bytes(field.width + 16);
    const auto limit16 = base + sizeof(deep::Memo);
    const auto limit8 = base + deep::bytes(field.width + 8);
    check(limit8 < limit16, "cap thresholds overlap");
    for (auto cap : {limit16 - 1, limit16}) {
        qt::Field out(0);
        qt::Work work{};
        deep::Stats stats{};
        const int clock = deep::attempt(field, out, -1, cap, work, stats);
        check(clock >= 0, "supported deep action refused");
        field_equals(out, want);
        check(work.peak_bytes <= cap, "deep peak exceeds cap");
        if (cap == limit16) {
            check(stats.sixteen == 1 && stats.hits > 0, "16-step exact cap");
        } else {
            check(stats.sixteen == 0 && stats.eight == 2,
                  "16-step cap minus one");
        }
    }
    for (auto cap : {limit8 - 1, limit8}) {
        qt::Field out(0);
        qt::Work work{};
        deep::Stats stats{};
        const int clock = deep::attempt(field, out, -1, cap, work, stats);
        if (cap == limit8 - 1) {
            check(clock < 0 && out.width == 0 && out.words.empty(),
                  "8-step partial publication");
        } else {
            check(clock >= 0 && stats.eight == 2, "8-step exact cap");
            field_equals(out, want);
        }
        check(work.peak_bytes <= cap, "8-step peak exceeds cap");
    }
    // Preserve every sample of the 32-probe predictor, then change a real
    // unsampled source cell. The predictor may choose the same kernel, but
    // its observation cannot authorize equal outputs.
    Half large;
    for (int index = 0; index < 4096; ++index) {
        large.push_back(motif[index % 8]);
    }
    const std::size_t width = 2 * large.size();
    const std::size_t cores = (width + 31U) / 32U;
    std::vector<bool> sampled(large.size(), false);
    for (unsigned probe = 0; probe < 32; ++probe) {
        const auto lo = probe * cores / 32, hi = (probe + 1) * cores / 32;
        std::size_t index = 0;
        if (probe == 31) {
            index = cores - 1;
        } else if (probe != 0) {
            index = lo + (deep::spread(width + probe) % (hi - lo));
        }
        const auto start = index < 2 ? 0 : (16 * index) - 24;
        for (std::size_t position = start;
             position < start + 64 && position < large.size(); ++position) {
            sampled[position] = true;
        }
    }
    std::size_t changed = 0;
    while (changed < large.size() && sampled[changed]) {
        ++changed;
    }
    check(changed < large.size(), "no unsampled interior");
    Half altered = large;
    altered[changed] = std::uint8_t((altered[changed] + 1) % 19);
    for (const auto &source : {large, altered}) {
        const auto expected = literal(source, -1, 16);
        auto result =
            causal_add::advance_folded(source, -1, 16, 4U << 20U, false, true);
        check(std::pair{result.pairs, result.center} == expected,
              "sample-alias endpoint");
        check(result.work.tile_sixteen_actions > 0,
              "sample-alias did not try deep action");
    }
    check(literal(large, -1, 16) != literal(altered, -1, 16),
          "sample alias is not distinguishing");
    std::cout << "deep16 " << actual.work.tile_sixteen_actions << " hits "
              << actual.work.tile_sixteen_hits << " thresholds " << limit8
              << " " << limit16 << '\n';
} catch (const std::exception &error) {
    std::cerr << error.what() << '\n';
    return 1;
}
