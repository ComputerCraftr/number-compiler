#ifndef NUMBER_COMPILER_NATIVE_REVERSE_RAW_RADIX_FACES_HPP
#define NUMBER_COMPILER_NATIVE_REVERSE_RAW_RADIX_FACES_HPP

#include "diagonal_actions.hpp"
#include <array>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace rev10::raw_faces {
// Zero-extended, fixed-coordinate directed source. Unlike C0 admission,
// these are exact ranks (no exterior may-sets). A face request is a window
// on one diagonal plus one independently ordered units port. Both diagonals
// share the same root; neither an endpoint nor a temporal row is retained.
struct Demand { int tick, start, count, unit; };
struct Result {
    std::array<std::string, 2> digits;
    std::array<int, 2> units{-1, -1};
    std::uint64_t work = 0, tiles = 0, fringe = 0, represented = 0, visits = 0;
    std::uint64_t live_bytes = 0;
    bool refused = false;
};
struct Refused {};
inline Result issue(std::string_view source, int multiplier,
                    const std::array<Demand, 2> &demands,
                    std::uint64_t cap, std::string_view support = {}) {
    if ((multiplier != 2 && multiplier != 5) || source.empty() || source.size() > 4096 ||
        std::any_of(source.begin(), source.end(), [](char d) {return static_cast<unsigned char>(d) > 9U;}) ||
        (!support.empty() && support.size() != 128)) {
        throw std::invalid_argument("invalid raw radix source");
    }
    int last = -1, end = 0;
    for (const auto &d : demands) {
        if (d.tick == -1 && d.count == 0) continue;
        if (d.tick < 0 || d.tick > 16384 || d.tick % 2 || d.start < 0 || d.count < 1 ||
            d.start > 4096 || d.count > 4096 - d.start || d.unit < 0 || d.unit >= 4096)
            throw std::invalid_argument("invalid raw radix face demand");
        last = std::max(last, d.tick);
        end = std::max(end, std::max(d.start + d.count, d.unit + 1));
    }
    if (last < 0) throw std::invalid_argument("empty raw radix demand");
    Result out;
    const int columns = (end + 3) / 4;
    // Two one-byte ranks per column, overwritten in descending order.
    // Source bytes are immutable caller input; only selected output bytes
    // and this one antidiagonal are allocated here.
    auto charge = [&](std::uint64_t n) {
        if (n > cap - out.work) throw Refused{};
        out.work += n;
    };
    auto represent = [&](std::uint64_t n) {
        if (multiplier == 5 && n > cap - out.represented) throw Refused{};
        out.represented += n;
    };
    try {
        charge(std::uint64_t(2 * columns) + (support.empty() ? 0U : 1280U));
        // Verify the compiled local factor, independently of the atlas. The
        // quinary mask remains the high index in both orientations.
        if (!support.empty()) {
            for (int r = 0; r < 32; ++r) for (int h = 0; h < 4; ++h) {
                int qb = 0, sq = 0;
                for (int a = 0; a < 5; ++a) for (int b = 0; b < 2; ++b) {
                    if (((r >> a) & (h >> b) & 1) == 0) continue;
                    const int z = multiplier == 2 ? 2 * a + b : 5 * b + a;
                    qb |= 1 << (multiplier == 2 ? z / 5 : z % 2);
                    sq |= 1 << (multiplier == 2 ? z % 5 : z / 2);
                }
                if (static_cast<unsigned char>(support[std::size_t(4*r+h)]) != (32*qb+sq))
                    throw std::invalid_argument("invalid raw radix compiled factor");
            }
        }
        std::vector<std::array<std::uint8_t, 2>> faces(std::size_t(columns), {0, 0});
        out.live_bytes = std::uint64_t(2 * columns);
        for (std::size_t i = 0; i < demands.size(); ++i) {
            if (demands[i].tick >= 0) {
                charge(std::uint64_t(demands[i].count));
                out.digits[i].assign(std::size_t(demands[i].count), char(0));
                out.units[i] = 0;
                out.live_bytes += std::uint64_t(demands[i].count);
            }
        }
        const Table table(4, multiplier);
        const int chart = multiplier == 2 ? 1 : 0;
        auto capture = [&](int t, int x, int d) {
            for (std::size_t i = 0; i < demands.size(); ++i) {
                const auto &want = demands[i];
                if (want.tick != t) continue;
                if (x == want.unit) { charge(1); out.units[i] = d; }
                if (x >= want.start && x - want.start < want.count) {
                    charge(1);
                    out.digits[i][std::size_t(x-want.start)] = static_cast<char>(d);
                }
            }
        };
        int live_lo = 0, live_hi = -1;
        for (int a = -4; a <= last; a += 4) {
            bool capture_wave = false;
            for (const auto &d : demands)
                capture_wave = capture_wave || (d.tick >= a && d.tick <= a+6);
            // Zero exterior cannot create a nonzero port. Only the two
            // seed-intersecting waves can introduce new source support.
            const int lo = a <= 0 ? 0 : live_lo;
            const int hi = a <= 0 ? std::min(columns-1, int((source.size()+7)/4))
                                   : std::min(columns-1, live_hi+1);
            if (hi < lo) break;
            // A raw radix cell at (t,x) depends only on (t-1,x-1)
            // and (t-1,x). A tile (a,i) covers t=a+row+col,
            // x=4*i+col. Every ancestor of a demanded coordinate z
            // therefore has 4*i <= z and 4*i+tick-a >= z.
            // Build the exact conservative tile cover of both demand cones
            // before touching their faces; the units port has its own cone.
            std::array<std::pair<int,int>,4> cones{};
            int cone_count=0;
            for (const auto &d : demands) {
                if (d.tick < 0 || d.tick < a) continue;
                charge(4);
                auto cover = [&](int first,int last_x) {
                    const int lower = std::max(0,first-(d.tick-a));
                    cones[std::size_t(cone_count++)] = {(lower+3)/4,last_x/4};
                };
                cover(d.start,d.start+d.count-1);
                cover(d.unit,d.unit);
            }
            int next_lo = columns, next_hi = -1;
            auto store = [&](int i, int e, int n) {
                faces[std::size_t(i)] = {static_cast<std::uint8_t>(e),static_cast<std::uint8_t>(n)};
                if (e || n) { next_lo=std::min(next_lo,i); next_hi=std::max(next_hi,i); }
            };
            for (int i = hi; i >= lo; --i) {
                ++out.visits;
                bool needed = false;
                for (int k=0;k<cone_count;++k) {
                    const auto [first,last_column]=cones[std::size_t(k)];
                    needed = needed || (first<=i && i<=last_column);
                }
                if (!needed) {
                    charge(3); // geometry visit and two zero writes; no face read
                    store(i,0,0);
                    continue;
                }
                charge(5); // visit, two reads, two writes (including zero faces)
                const int x = 4*i;
                const int w = i ? faces[std::size_t(i-1)][0] : 0;
                const int s = faces[std::size_t(i)][1];
                if (a > 0 && a+6 <= last && !capture_wave && x+3 < end) {
                    if (!w && !s) { store(i,0,0); continue; }
                    charge(1); represent(16); ++out.tiles;
                    const auto [e,n] = table.eval(chart,w,s);
                    store(i,e,n);
                    continue;
                }
                int ws[4]{}, ns[4]{}, es[4]{};
                table.unpack(w,table.rad[chart][0],ws);
                table.unpack(s,table.rad[chart][1],ns);
                for (int row = 0; row < 4; ++row) {
                    int e = ws[row];
                    for (int col = 0; col < 4; ++col) {
                        const int t=a+row+col, xx=x+col;
                        int &n=ns[col];
                        if (t < 0 || t > last || xx >= end) { e=0; n=0; continue; }
                        if (t == 0) {
                            const int d = xx < int(source.size()) ? static_cast<unsigned char>(source[std::size_t(xx)]) : 0;
                            e = multiplier==2 ? d%5 : d/2;
                            n = multiplier==2 ? d/5 : d%2;
                        } else {
                            charge(1); represent(1); ++out.fringe;
                            if (support.empty()) {
                                const auto result = gate(multiplier,10/multiplier, ((t+chart)&1)!=0,e,n);
                                e=result.first; n=result.second;
                            } else {
                                const bool odd = (t&1)!=0;
                                const int r = odd ? e : n, h = odd ? n : e;
                                const auto value=static_cast<unsigned char>(support[std::size_t(4*(1<<r)+(1<<h))]);
                                const int b=std::countr_zero(unsigned(value>>5));
                                const int q=std::countr_zero(unsigned(value&31));
                                e=odd ? b:q; n=odd ? q:b;
                            }
                        }
                        if ((t&1)==0) capture(t,xx,multiplier==2 ? e+5*n : 2*e+n);
                    }
                    es[row]=e;
                }
                // Even side: output face radices agree with input face
                // radices of the adjacent square (alternating periods two).
                store(i,table.pack(es,table.rad[chart][0]),table.pack(ns,table.rad[chart][1]));
            }
            live_lo=next_lo; live_hi=next_hi;
        }
        for (std::size_t i=0;i<demands.size();++i) if (demands[i].tick>=0 &&
            (out.units[i]<0 || std::any_of(out.digits[i].begin(),out.digits[i].end(),[](char d){return static_cast<unsigned char>(d)>9U;})))
            throw std::logic_error("raw radix face was not captured");
    } catch (const Refused &) {
        out.digits={}; out.units={-1,-1}; out.refused=true;
    }
    return out;
}
} // namespace rev10::raw_faces
#endif
