// Standalone exact audit: c++ -O2 -std=c++20 native_q19_border_frontier.cpp -o
// audit
#include "../../../src/number_compiler/kernels/native_reverse/q19_border_frontier.hpp"
#include <cassert>
#include <iostream>
#include <random>
#include <vector>

using namespace causal_add;
using namespace causal_add::border;
using V = std::vector<unsigned>;
std::uint64_t marks = 0, endpoints = 0;
void check_leaf(const V &s, unsigned a, unsigned b, bool growth,
                unsigned prior) {
    Planes p{};
    const unsigned n = unsigned(s.size());
    for (unsigned i = 0; i < n; ++i)
        put(p, i, s[i]);
    const auto r = leaf(p, n, a, b, growth, prior);
    V low(n), high(n), lin(n), hin(n), lout(n), hout(n);
    unsigned c = a;
    for (unsigned i = 0; i < n; ++i) {
        lin[i] = c;
        low[i] = (s[i] + c) % 10;
        c = lout[i] = (s[i] + c) / 10;
    }
    assert(apply(bilateral(p, n).forward, a) == c);
    c = b;
    for (unsigned i = n; i-- > 0;) {
        hin[i] = c;
        high[i] = (s[i] + c) % 10;
        c = hout[i] = (s[i] + c) / 10;
    }
    assert(apply(bilateral(p, n).backward, b) == c);
    for (unsigned i = 0; i < n; ++i) {
        unsigned lo = 0, hi = 0;
        for (unsigned k = 0; k < 4; ++k) {
            lo |= unsigned((r.mark.low[k] >> i) & 1U) << k;
            hi |= unsigned((r.mark.high[k] >> i) & 1U) << k;
        }
        assert(lo == low[i] && hi == high[i]);
        assert(((r.mark.incoming_low >> i) & 1U) == lin[i] &&
               ((r.mark.incoming_high >> i) & 1U) == hin[i]);
        assert(((r.mark.outgoing_low >> i) & 1U) == lout[i] &&
               ((r.mark.outgoing_high >> i) & 1U) == hout[i]);
        assert(digit(r.output, i) ==
               low[i] + (growth ? (i ? high[i - 1] : prior) : high[i]));
        ++marks;
    }
}
void serial(V &s, int &center) {
    V full = s;
    if (center >= 0)
        full.push_back(unsigned(2 * center));
    full.insert(full.end(), s.rbegin(), s.rend());
    V d;
    unsigned c = 0;
    for (unsigned x : full) {
        d.push_back((x + c) % 10);
        c = (x + c) / 10;
    }
    if (c)
        d.push_back(c);
    s.resize(d.size() / 2);
    for (std::size_t i = 0; i < s.size(); ++i)
        s[i] = d[i] + d[d.size() - 1 - i];
    center = d.size() % 2 ? int(d[s.size()]) : -1;
}
void check_bank(V s, int center, unsigned ticks,
                std::uint64_t cap = 16ULL << 20) {
    Work w;
    Bank bank(cap, w, center);
    assert(bank.admit([&](std::size_t i) { return s[i]; }, s.size(), false));
    for (unsigned i = 0; i < ticks; ++i) {
        try {
            try {
                bank.step();
            } catch (const Refused &) {
                bank.reclaim();
                bank.step();
            }
        } catch (const Refused &) {
            break;
        }
        serial(s, center);
        V got;
        bank.output([&](unsigned d) { got.push_back(d); });
        assert(got == s && bank.center == center);
        ++endpoints;
    }
    // Budget refusal cannot mutate the last committed root or center.
    V got;
    bank.output([&](unsigned d) { got.push_back(d); });
    assert(got == s && bank.center == center && w.peak_bytes <= cap);
}
// All 44 ports must remain distinct, regardless of insertion order. A
// reclaimed nonzero source must actually reuse a previously marked action.
void check_response_bank() {
    ResponseRow row;
    std::array<bool, 44> seen{};
    for (unsigned a = 0; a < 2; ++a)
        for (unsigned b = 0; b < 2; ++b) {
            auto i = receiving_slot(a, b, false, 9);
            assert(i < 44 && !seen[i]);
            seen[i] = true;
            for (unsigned d = 0; d < 10; ++d) {
                i = receiving_slot(a, b, true, d);
                assert(i < 44 && !seen[i]);
                seen[i] = true;
            }
        }
    for (unsigned i = 44; i-- > 0;) {
        assert(!row.get(i));
        row.set(i, i + 1);
    }
    for (unsigned i = 0; i < 44; ++i)
        assert(seen[i] && row.get(i) == i + 1);
    Work w;
    Bank bank(16ULL << 20, w, -1);
    V source(16384, 18);
    int center = -1;
    bank.admit_period([](auto) { return 18U; }, source.size(), 1);
    assert(w.nodes == 1); // one run, not a tree of copies
    std::uint64_t reused = 0;
    for (unsigned i = 0; i < 12; ++i) {
        bank.step();
        serial(source, center);
        const auto retained = w.retained_actions;
        bank.reclaim();
        const auto hits = w.hits;
        bank.step();
        serial(source, center);
        if (w.retained_actions > retained)
            reused += w.hits - hits;
        V got;
        bank.output([&](unsigned d) { got.push_back(d); });
        assert(got == source && bank.center == center);
    }
    assert(reused > 0);
    std::cout << "44 distinct response slots; retained-source hits=" << reused
              << "\n";
}
int main() {
    check_response_bank();
    std::mt19937 rng(9917);
    for (unsigned n = 1; n <= 4; ++n) {
        unsigned count = 1;
        for (unsigned i = 0; i < n; ++i)
            count *= 19;
        for (unsigned z = 0; z < count; ++z) {
            V s(n);
            unsigned q = z;
            for (auto &x : s) {
                x = q % 19;
                q /= 19;
            }
            for (unsigned a = 0; a < 2; ++a)
                for (unsigned b = 0; b < 2; ++b) {
                    check_leaf(s, a, b, false, 0);
                    check_leaf(s, a, b, true, (z + a + b) % 10);
                }
        }
    }
    for (unsigned n : {31, 32, 33, 63, 64})
        for (unsigned trial = 0; trial < 200; ++trial) {
            V s(n);
            for (auto &x : s)
                x = rng() % 19;
            for (unsigned a = 0; a < 2; ++a)
                for (unsigned b = 0; b < 2; ++b) {
                    check_leaf(s, a, b, false, 0);
                    check_leaf(s, a, b, true, rng() % 10);
                }
        }
    for (unsigned n :
         {1, 31, 63, 64, 65, 127, 128, 129, 191, 192, 193, 255, 256, 257}) {
        for (unsigned value = 1; value < 19; ++value)
            for (int center : {-1, 0, 5, 9})
                check_bank(V(n, value), center, 12);
        for (unsigned trial = 0; trial < 8; ++trial) {
            V s(n);
            for (auto &x : s)
                x = rng() % 19;
            s[0] = 1 + rng() % 18;
            check_bank(s, trial % 2 ? int(rng() % 10) : -1, 40);
        }
    }
    check_bank(V(512, 18), -1, 100, 65536);
    std::cout << "joint marked columns=" << marks
              << " recursive endpoints=" << endpoints << "\n";
}
