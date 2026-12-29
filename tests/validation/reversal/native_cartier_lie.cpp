#include "cartier_lie_ring.hpp"
#include "dense_digitplanes.hpp"
#include "dense_macro_action.hpp"
#include "dense_macro_bank.hpp"
#include <algorithm>
#include <cassert>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <string_view>

namespace cartier = reflected_multiply::cartier;
namespace macro_detail = reflected_multiply::dense::macro_detail;
using reflected_multiply::dense::digitplanes;
using reflected_multiply::dense::four_tick_wave;
using reflected_multiply::dense::MacroWork;
using reflected_multiply::dense::try_cartier_wave;
using reflected_multiply::dense::uniform_planes;
constexpr int decimal_base = 10;
constexpr int section_trials = 5000;
constexpr int port_trials = 200;
constexpr int seam_trials = 80;
constexpr unsigned section_seed = 731;
constexpr unsigned port_seed = 418;
constexpr unsigned seam_seed = 196;
constexpr unsigned max_section_width = 32;
constexpr unsigned max_motif_width = 6;
constexpr int exponent_bits = 4096;
constexpr std::size_t seam_margin = 512;
constexpr int half_base = decimal_base / 2;

template <int M> std::string scalar_pair(std::string_view word) {
    constexpr int base = decimal_base / M;
    const auto period = word.size();
    std::string out(period, '0');
    for (std::size_t index = 0; index < period; ++index) {
        int left = word[(index + (2 * period) - 2) % period] - '0';
        int middle = word[(index + period - 1) % period] - '0';
        int right = word[index] - '0';
        out[index] = static_cast<char>(
            '0' + (M * (((M * (middle % base)) + (right / base)) % base)) +
            (((M * (left % base)) + (middle / base)) / base));
    }
    return out;
}

template <int M> void section_controls(unsigned seed) {
    std::mt19937 rng(seed + static_cast<unsigned>(M));
    for (int trial = 0; trial < section_trials; ++trial) {
        std::string word(1 + (rng() % max_section_width), '0');
        for (auto &digit : word) {
            digit = static_cast<char>('0' + (rng() % decimal_base));
        }
        auto sections = cartier::Sections::split(word);
        assert(sections.reflect().reflect().join(word.size()) == word);
        assert(
            sections.template left<M>().template left<decimal_base / M>().join(
                word.size()) == cartier::rotate(word, word.size() - 1));
        auto pair = cartier::pair_action<M>(word);
        assert(pair == scalar_pair<M>(word));
        // S_m^-1 = J S_(10/m) J. On an odd period use the actual
        // reversed ring (a different chart origin than the doubled chart).
        std::reverse(pair.begin(), pair.end());
        pair = cartier::pair_action<decimal_base / M>(pair);
        std::reverse(pair.begin(), pair.end());
        assert(pair == word);
    }
    std::cout << M << " exact section and inverse controls: 5000\n";
}

template <int M>
unsigned check_live_ports(const cartier::Cycle &cycle,
                          const cartier::Point &canonical, std::mt19937 &rng) {
    unsigned checks = 0;
    for (auto lanes : {1, 2, 7, 31, 32, 63, 64}) {
        const std::size_t before = rng() % 511;
        const auto target = cycle.power(before, canonical.phase);
        const auto row = cartier::rotate(target.word, target.phase);
        // Feed a full causal support before the requested cut. This is
        // an independent packed scan in the old native kernel.
        const auto cut =
            (4 * static_cast<std::size_t>(lanes)) + (rng() % max_section_width);
        auto state = uniform_planes({0, 0, 0, 0});
        for (std::size_t index = 0; index < cut; ++index) {
            digitplanes<M>(
                {state, row[index % row.size()] - '0', lanes, true, false});
        }
        MacroWork work;
        macro_detail::BandRegion region{
            0, cut, 0, before, canonical.phase, &cycle, row, {}, {},
        };
        assert(region.template outlet<M>({cut, lanes, work}) ==
               macro_detail::encode<M>(state, lanes));
        assert(work.cartier_port_builds == 1);
        assert(region.template outlet<M>({cut, lanes, work}) ==
               macro_detail::encode<M>(state, lanes));
        assert(work.cartier_port_builds == 1);
        // The same spatial phase at another live height is not the
        // same packed response. Reject partial-lane cache aliasing.
        const int other = lanes == 1 ? 2 : 1;
        auto control = uniform_planes({0, 0, 0, 0});
        const auto safe_cut = cut + (4 * row.size());
        for (std::size_t index = 0; index < safe_cut; ++index) {
            digitplanes<M>({
                control,
                row[index % row.size()] - '0',
                other,
                true,
                false,
            });
        }
        // Ensure enough columns even for a period-one lane-two cut.
        const auto safe = std::max(safe_cut, static_cast<std::size_t>(8));
        for (std::size_t index = safe_cut; index < safe; ++index) {
            digitplanes<M>({
                control,
                row[index % row.size()] - '0',
                other,
                true,
                false,
            });
        }
        assert(region.template outlet<M>({safe, other, work}) ==
               macro_detail::encode<M>(control, other));
        assert(work.cartier_port_builds == 2);
        ++checks;
    }
    return checks;
}

template <int M> void port_controls(unsigned seed) {
    std::mt19937 rng(seed + static_cast<unsigned>(M));
    unsigned admitted = 0;
    unsigned checks = 0;
    for (int trial = 0; trial < port_trials; ++trial) {
        std::string word(1 + (rng() % max_motif_width), '0');
        for (auto &digit : word) {
            digit = static_cast<char>('0' + (rng() % decimal_base));
        }
        const auto canonical = cartier::canonical(word);
        std::uint64_t states = 0;
        std::uint64_t cells = 0;
        auto graph = cartier::close<M>(canonical.word, {states, cells});
        if (!graph) {
            continue;
        }
        ++admitted;
        checks += check_live_ports<M>(*graph, canonical, rng);
        // Independent small literal orbit; huge exponent uses the proven
        // group order. The test loops over a bounded finite order, never
        // over the represented 2^4096 ticks.
        const auto order = graph->order();
        if (order == 0) {
            throw std::runtime_error("closed Cartier graph has zero order");
        }
        std::size_t exponent = 1 % order;
        for (int bit = 0; bit < exponent_bits; ++bit) {
            exponent = 2 * exponent % order;
        }
        auto expected = cartier::rotate(canonical.word, canonical.phase);
        for (std::size_t iteration = 0; iteration < exponent; ++iteration) {
            expected = scalar_pair<M>(expected);
        }
        const auto power = graph->dyadic({4096, canonical.phase});
        assert(expected == cartier::rotate(power.word, power.phase));
    }
    assert(admitted > 80);
    std::cout << M << " closed graphs: " << admitted
              << ", full live-port comparisons: " << checks << "\n";
}

static std::string seam_word(std::mt19937 &rng, int trial, std::size_t &ticks) {
    std::string first_word(1 + (rng() % max_motif_width), '0');
    std::string second_word(1 + (rng() % max_motif_width), '0');
    for (auto &digit : first_word) {
        digit = static_cast<char>('0' + (rng() % decimal_base));
    }
    for (auto &digit : second_word) {
        digit = static_cast<char>('0' + (rng() % decimal_base));
    }
    constexpr std::size_t minimum_ticks = 1024;
    constexpr unsigned tick_choices = 128;
    ticks = minimum_ticks + (std::size_t{4} * (rng() % tick_choices));
    std::string seed = "1";
    while (seed.size() < (2 * ticks) + seam_margin) {
        seed += first_word;
    }
    if ((trial % 2) != 0) {
        seed += '7';
        while (seed.size() < (4 * ticks) + (2 * seam_margin)) {
            seed += second_word;
        }
    } else {
        while (seed.size() < (4 * ticks) + (2 * seam_margin)) {
            seed += first_word;
        }
    }
    if (seed.back() == '0') {
        seed.back() = '9';
    }
    return seed;
}

template <int M> void seam_controls(unsigned rng_seed) {
    std::mt19937 rng(rng_seed + static_cast<unsigned>(M));
    unsigned admitted = 0;
    for (int trial = 0; trial < seam_trials; ++trial) {
        std::size_t ticks = 0;
        const auto seed = seam_word(rng, trial, ticks);
        std::uint64_t action_updates = 0;
        std::uint64_t baseline_updates = 0;
        std::uint64_t front_columns = 0;
        std::uint64_t front_probes = 0;
        std::uint64_t train_columns = 0;
        std::uint64_t train_words = 0;
        std::uint64_t train_lookups = 0;
        std::uint64_t table_bytes = 0;
        double ms = 0;
        MacroWork work;
        const auto actual =
            try_cartier_wave<M>(seed, ticks, action_updates, work);
        if (!actual) {
            continue;
        }
        const auto expected = four_tick_wave<M>(
            seed, ticks, baseline_updates, front_columns, front_probes,
            train_columns, train_words, train_lookups, table_bytes, ms, false);
        assert(*actual == expected);
        assert(work.cartier_regions > 0 &&
               work.cartier_digits >= actual->size() / 3);
        assert(work.cartier_band_words >= work.cartier_digits);
        ++admitted;
    }
    assert(admitted >= 20);
    // A nonclosing graph is not a license to extrapolate a prefix.
    const auto canonical = cartier::canonical("0123456789");
    std::uint64_t st = 0;
    std::uint64_t cells = 0;
    assert(!cartier::close<M>(canonical.word, {st, cells}) &&
           st == cartier::max_states);
    std::cout << M << " admitted randomized seam comparisons: " << admitted
              << "\n";
}
int main() try {
    section_controls<2>(section_seed);
    section_controls<half_base>(section_seed);
    port_controls<2>(port_seed);
    port_controls<half_base>(port_seed);
    seam_controls<2>(seam_seed);
    seam_controls<half_base>(seam_seed);
} catch (const std::exception &error) {
    std::cerr << error.what() << '\n';
    return 1;
} catch (...) {
    std::cerr << "unexpected exception in Cartier Lie controls\n";
    return 1;
}
