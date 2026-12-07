#include "dense_macro_action.hpp"
#include <cassert>
#include <iostream>
#include <random>

using namespace rev10;
using namespace rev10::dense;

template <int M> std::string scalar_pair(std::string_view w) {
    constexpr int Q = 10 / M;
    const auto p = w.size();
    std::string out(p, '0');
    for (std::size_t i = 0; i < p; ++i) {
        int a = w[(i + 2 * p - 2) % p] - '0', b = w[(i + p - 1) % p] - '0',
            c = w[i] - '0';
        out[i] = static_cast<char>('0' + M * ((M * (b % Q) + c / Q) % Q) +
                                   (M * (a % Q) + b / Q) / Q);
    }
    return out;
}

template <int M> void section_controls() {
    std::mt19937 rng(731 + M);
    for (int i = 0; i < 5000; ++i) {
        std::string w(1 + rng() % 32, '0');
        for (auto &c : w)
            c = static_cast<char>('0' + rng() % 10);
        auto s = cartier::Sections::split(w);
        assert(s.reflect().reflect().join(w.size()) == w);
        assert(s.template left<M>().template left<10 / M>().join(w.size()) ==
               cartier::rotate(w, w.size() - 1));
        auto t = cartier::pair_action<M>(w);
        assert(t == scalar_pair<M>(w));
        // S_m^-1 = J S_(10/m) J. On an odd period use the actual
        // reversed ring (a different chart origin than the doubled chart).
        std::reverse(t.begin(), t.end());
        t = cartier::pair_action<10 / M>(t);
        std::reverse(t.begin(), t.end());
        assert(t == w);
    }
    std::cout << M << " exact section and inverse controls: 5000\n";
}

template <int M> void port_controls() {
    std::mt19937 rng(418 + M);
    unsigned admitted = 0, checks = 0;
    for (int trial = 0; trial < 200; ++trial) {
        std::string w(1 + rng() % 6, '0');
        for (auto &c : w)
            c = static_cast<char>('0' + rng() % 10);
        const auto q = cartier::canonical(w);
        std::uint64_t states = 0, cells = 0;
        auto graph = cartier::close<M>(q.word, states, cells);
        if (!graph)
            continue;
        ++admitted;
        for (auto lanes : {1, 2, 7, 31, 32, 63, 64}) {
            const std::size_t before = rng() % 511;
            const auto target = graph->power(before, q.phase);
            const auto row = cartier::rotate(target.word, target.phase);
            // Feed a full causal support before the requested cut. This is
            // an independent packed scan in the old native kernel.
            const auto cut = 4 * static_cast<std::size_t>(lanes) + rng() % 32;
            auto state = uniform_planes({0, 0, 0, 0});
            for (std::size_t j = 0; j < cut; ++j)
                digitplanes<M>(state, row[j % row.size()] - '0', lanes, true,
                               false);
            MacroWork work;
            macro_detail::BandRegion r{0,       cut, 0,  before, q.phase,
                                       &*graph, row, {}, {}};
            assert(r.template outlet<M>(cut, lanes, work) ==
                   macro_detail::encode<M>(state, lanes));
            assert(work.cartier_port_builds == 1);
            assert(r.template outlet<M>(cut, lanes, work) ==
                   macro_detail::encode<M>(state, lanes));
            assert(work.cartier_port_builds == 1);
            // The same spatial phase at another live height is not the
            // same packed response. Reject partial-lane cache aliasing.
            const int other = lanes == 1 ? 2 : 1;
            auto control = uniform_planes({0, 0, 0, 0});
            const auto safe_cut = cut + 4 * row.size();
            for (std::size_t j = 0; j < safe_cut; ++j)
                digitplanes<M>(control, row[j % row.size()] - '0', other, true,
                               false);
            // Ensure enough columns even for a period-one lane-two cut.
            const auto safe = std::max(safe_cut, static_cast<std::size_t>(8));
            for (std::size_t j = safe_cut; j < safe; ++j)
                digitplanes<M>(control, row[j % row.size()] - '0', other, true,
                               false);
            assert(r.template outlet<M>(safe, other, work) ==
                   macro_detail::encode<M>(control, other));
            assert(work.cartier_port_builds == 2);
            ++checks;
        }
        // Independent small literal orbit; huge exponent uses the proven
        // group order. The test loops over a bounded finite order, never
        // over the represented 2^4096 ticks.
        std::size_t exponent = 1 % graph->order();
        for (int bit = 0; bit < 4096; ++bit)
            exponent = 2 * exponent % graph->order();
        auto expected = cartier::rotate(q.word, q.phase);
        for (std::size_t i = 0; i < exponent; ++i)
            expected = scalar_pair<M>(expected);
        const auto power = graph->dyadic(4096, q.phase);
        assert(expected == cartier::rotate(power.word, power.phase));
    }
    assert(admitted > 80);
    std::cout << M << " closed graphs: " << admitted
              << ", full live-port comparisons: " << checks << "\n";
}

template <int M> void seam_controls() {
    std::mt19937 rng(196 + M);
    unsigned admitted = 0;
    for (int trial = 0; trial < 80; ++trial) {
        std::string a(1 + rng() % 6, '0'), b(1 + rng() % 6, '0');
        for (auto &c : a)
            c = static_cast<char>('0' + rng() % 10);
        for (auto &c : b)
            c = static_cast<char>('0' + rng() % 10);
        const std::size_t ticks = 1024 + 4 * (rng() % 128);
        std::string seed = "1";
        while (seed.size() < 2 * ticks + 512)
            seed += a;
        if (trial % 2) {
            seed += '7';
            while (seed.size() < 4 * ticks + 1024)
                seed += b;
        } else
            while (seed.size() < 4 * ticks + 1024)
                seed += a;
        if (seed.back() == '0')
            seed.back() = '9';
        std::uint64_t u = 0, v = 0, c = 0, d = 0, e = 0, f = 0, g = 0, h = 0;
        double ms = 0;
        MacroWork work;
        const auto actual = try_cartier_wave<M>(seed, ticks, u, work);
        if (!actual)
            continue;
        const auto expected =
            four_tick_wave<M>(seed, ticks, v, c, d, e, f, g, h, ms, false);
        assert(*actual == expected);
        assert(work.cartier_regions > 0 &&
               work.cartier_digits >= actual->size() / 3);
        assert(work.cartier_band_words >= work.cartier_digits);
        ++admitted;
    }
    assert(admitted >= 20);
    // A nonclosing graph is not a license to extrapolate a prefix.
    const auto q = cartier::canonical("0123456789");
    std::uint64_t st = 0, cells = 0;
    assert(!cartier::close<M>(q.word, st, cells) && st == cartier::max_states);
    std::cout << M << " admitted randomized seam comparisons: " << admitted
              << "\n";
}
int main() {
    section_controls<2>();
    section_controls<5>();
    port_controls<2>();
    port_controls<5>();
    seam_controls<2>();
    seam_controls<5>();
}
