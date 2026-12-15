#ifndef NUMBER_COMPILER_MAHLER_RANGE_HPP
#define NUMBER_COMPILER_MAHLER_RANGE_HPP

#include <Python.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <stdexcept>
#include <vector>

namespace mahler_range_detail {
using U = __uint128_t;
using Word = unsigned long long;
static_assert(sizeof(Word) == 8);
struct Limit : std::runtime_error {
    using std::runtime_error::runtime_error;
};
struct A192 {
    Word a, b, c;
    explicit A192(U q) : a(Word(q)), b(Word(q >> 64)), c(0) {}
    bool advance8(unsigned correction) {
        U x = 6561 * U(a) + correction;
        U y = 6561 * U(b) + (x >> 64);
        U z = 6561 * U(c) + (y >> 64);
        if (z >> 72) return false;
        a = (Word(x) >> 8) | (Word(y) << 56);
        b = (Word(y) >> 8) | (Word(z) << 56);
        c = Word(z >> 8);
        return true;
    }
    bool step(unsigned bit) {
        Word l = (a >> 1) | (b << 63), m = (b >> 1) | (c << 63), h = c >> 1;
        U x = 3 * U(l) + 2 * bit, y = 3 * U(m) + (x >> 64),
          z = 3 * U(h) + (y >> 64);
        a = Word(x);
        b = Word(y);
        c = Word(z);
        return (z >> 64) == 0;
    }
};
struct Solver {
    unsigned bits, depth, exit_limit, k, r;
    Word max_work, work = 0, positive = 0, raw = 0, left = 0, right = 0,
                   first = 0, last = 0, last_seed = 0, unresolved = 0;
    U mask, il, ir, pk, pr;
    Word R, Q;
    struct AtlasEntry { unsigned correction, cap; };
    static_assert(sizeof(AtlasEntry) == 8);
    std::array<AtlasEntry, 256> atlas;
    Word atlas_setup = 0, atlas_probes = 0, atlas_jumps = 0, scalar_steps = 0;
    std::vector<U> ranks, thresholds;
    std::vector<Word> table;
    void charge(Word n = 1) {
        if (n > max_work - work)
            throw Limit("Mahler range work budget exceeded");
        work += n;
    }
    static U pow3(unsigned n) {
        U x = 1;
        while (n--)
            x *= 3;
        return x;
    }
    // Newton inversion deliberately wraps modulo 2^128. Only the low depth bits
    // are used.
    static U inv3(unsigned n) {
        U x = 1, p = pow3(n);
        for (int i = 0; i < 7; ++i)
            x *= 2 - p * x;
        return x;
    }
    template <class F> void walk(unsigned i, unsigned stop, U c, U u, F &emit) {
        if (i == stop) {
            emit(c, u);
            return;
        }
        U d = U(1) << (i + 1), v = 3 * u;
        charge();
        walk(i + 1, stop, 3 * c, std::min(v, d), emit);
        charge();
        if (v > d)
            walk(i + 1, stop, 3 * c + (U(1) << i), v - d, emit);
    }
    void build_atlas() {
        charge(2048);
        atlas_setup = 2048;
        for (unsigned r = 0; r < 256; ++r) {
            unsigned a = r, c = 0, u = 1;
            for (unsigned i = 0; i < 8; ++i) {
                const unsigned bit = a & 1;
                c = 3 * c + (bit << i);
                a = (3 * a + bit) >> 1;
                if (u) {
                    const unsigned den = 1U << (i + 1), v = 3 * u;
                    u = bit && v <= den ? 0 : std::min(den, v - bit * den);
                }
            }
            atlas[r] = {c, u};
        }
    }
    unsigned exit_at(U inlet, U u) {
        A192 a(inlet);
        unsigned d = k, z = k + 1;
        // Keep short windows scalar. Selection is independent of the work cap.
        if (!atlas_setup && scalar_steps >= 16384 && r >= 8)
            build_atlas();
        while (atlas_setup && d + 16 < 125 && z + 7 <= exit_limit) {
            charge();
            ++atlas_probes;
            const auto entry = atlas[a.a & 255];
            // The fractional coordinate is twice the physical fraction.
            U raw = 6561 * u, debt = U(entry.correction) << (d + 1);
            // Localize the first exit from the unchanged inlet on rejection.
            if (!entry.cap || raw <= debt)
                break;
            U v = raw - debt, top = U(entry.cap) << d;
            if (v >= top) {
                u = entry.cap;
                d = 8;
            } else {
                u = v;
                d += 8;
            }
            while (d && !(u & 1)) {
                u >>= 1;
                --d;
            }
            if (!a.advance8(entry.correction))
                throw std::overflow_error(
                    "Mahler integer continuation overflow");
            ++atlas_jumps;
            z += 8;
        }
        while (z <= exit_limit) {
            charge();
            ++scalar_steps;
            if (d >= 125)
                throw std::overflow_error(
                    "Mahler fractional precision overflow");
            U lim = U(1) << (d + 1);
            unsigned bit = unsigned(a.a & 1);
            U v = 3 * u;
            if (bit && v <= lim)
                return z;
            if (bit)
                v -= lim;
            if (v >= lim) {
                u = 1;
                d = 0;
            } else {
                u = v;
                ++d;
            }
            if (!a.step(bit))
                throw std::overflow_error(
                    "Mahler integer continuation overflow");
            ++z;
        }
        return 0;
    }
    Solver(unsigned b, unsigned h, unsigned e, Word cap)
        : bits(b), depth(h), exit_limit(e), k(h / 2), r(h - k), max_work(cap),
          mask((U(1) << h) - 1), il(inv3(k)), ir(inv3(h)), pk(pow3(k)),
          pr(pow3(r)), R(Word(1) << r), Q(Word(1) << (b - k)) {}
    void run(Word expected) {
        ranks.push_back(U(1) << k);
        U u = 1;
        for (unsigned j = 1; j <= k; ++j) {
            U d = U(1) << j;
            u *= 3;
            if (u > d)
                u -= d;
            ranks.push_back(u << (k - j));
        }
        std::sort(ranks.begin(), ranks.end());
        ranks.erase(std::unique(ranks.begin(), ranks.end()), ranks.end());
        if (ranks.size() > 256)
            throw std::overflow_error("Mahler rank overflow");
        for (U v : ranks)
            thresholds.push_back((pr * v - 1) >> (k + 1));
        // Capacity is preflighted by the greedy cylinder recurrence. Verify
        // both bounds while filling, without walking the right tree twice.
        if (!expected || expected > max_work)
            throw Limit("invalid right capacity");
        table.reserve(expected);
        auto add = [&](U c, U) {
            if (right >= expected)
                throw std::invalid_argument("incorrect right word count");
            ++right;
            Word key = Word(ir * c) & (R - 1);
            auto rank =
                std::lower_bound(thresholds.begin(), thresholds.end(), c) -
                thresholds.begin();
            if (size_t(rank) >= ranks.size())
                throw std::logic_error("right cutoff outside rank domain");
            table.push_back((key << 8) | Word(rank));
        };
        walk(0, r, 0, 1, add);
        if (right != expected)
            throw std::invalid_argument("incorrect right word count");
        std::sort(table.begin(), table.end());
        // A high-byte directory narrows binary search on larger sorted windows.
        std::array<unsigned, 257> start{};
        const bool bucket = right >= 4096;
        const unsigned shift = r > 8 ? r - 8 : 0;
        if (bucket) {
            unsigned cursor = 0;
            for (unsigned i = 0; i < 256; ++i) {
                charge();
                while (cursor < right && (table[cursor] >> (shift + 8)) < i)
                    ++cursor;
                start[i] = cursor;
            }
            start[256] = unsigned(right);
        }
        auto bound = [&](Word key) {
            if (key == R)
                return table.end();
            auto begin = table.begin(), end = table.end();
            if (bucket) {
                unsigned i = unsigned(key >> shift);
                begin += start[i];
                end = table.begin() + start[i + 1];
            }
            return std::lower_bound(begin, end, key << 8);
        };
        auto consume = [&](U c, U u0) {
            ++left;
            auto it = std::lower_bound(ranks.begin(), ranks.end(), u0);
            if (it == ranks.end() || *it != u0)
                throw std::logic_error("foreign left cutoff");
            Word rank = Word(it - ranks.begin());
            U X = (-il * c) & mask;
            Word h = Word(X >> k), s = (h - Q + 1) & (R - 1);
            auto range = [&](Word lo, Word hi) {
                charge();
                auto a = bound(lo), b = bound(hi + 1);
                for (; a != b; ++a) {
                    charge();
                    ++raw;
                    Word f = *a;
                    if ((f & 255) > rank)
                        continue;
                    U seed = (X - (U(f >> 8) << k)) & mask;
                    if (!seed)
                        continue;
                    if (seed >= (U(1) << bits))
                        throw std::logic_error("seed range mismatch");
                    ++positive;
                    U t = (pk * seed + c) >> k;
                    unsigned out = exit_at(t, u0);
                    if (!out) {
                        ++unresolved;
                        continue;
                    }
                    if (out <= depth)
                        throw std::logic_error("early first exit");
                    if (!first || out < first)
                        first = out;
                    if (out > last || (out == last && Word(seed) < last_seed)) {
                        last = out;
                        last_seed = Word(seed);
                    }
                }
            };
            if (s <= h)
                range(s, h);
            else {
                range(s, R - 1);
                range(0, h);
            }
        };
        walk(0, k, 0, 1, consume);
    }
};
} // namespace mahler_range_detail
static PyObject *mahler_range(PyObject *, PyObject *args) {
    if (PyTuple_GET_SIZE(args) != 5) {
        PyErr_SetString(PyExc_TypeError, "expected five integer bounds");
        return nullptr;
    }
    unsigned long bounds[5];
    for (int i = 0; i < 5; ++i) {
        PyObject *item = PyTuple_GET_ITEM(args, i);
        if (!PyLong_CheckExact(item)) {
            PyErr_SetString(PyExc_TypeError, "expected exact integer bounds");
            return nullptr;
        }
        bounds[i] = PyLong_AsUnsignedLong(item);
        if (PyErr_Occurred())
            return nullptr;
        if (bounds[i] > 1000000) {
            PyErr_SetString(PyExc_ValueError, "Mahler bound out of range");
            return nullptr;
        }
    }
    const unsigned bits = bounds[0], depth = bounds[1], exit_limit = bounds[2];
    const unsigned long long max_work = bounds[3], right_count = bounds[4];
    if (depth < 2 || depth > 90 || bits < depth / 2 || bits > depth ||
        bits > 56 || exit_limit > 190 || !max_work || exit_limit < depth ||
        right_count > max_work || right_count > (1ULL << (depth - depth / 2))) {
        PyErr_SetString(PyExc_ValueError, "invalid Mahler range bounds");
        return nullptr;
    }
    try {
        mahler_range_detail::Solver s(bits, depth, exit_limit, max_work);
        s.run(right_count);
        return Py_BuildValue("(KKKKKKKKKKKKK)", s.positive, s.raw, s.left, s.right,
                             s.first, s.last, s.last_seed, s.unresolved,
                             s.work, s.atlas_setup, s.atlas_probes, s.atlas_jumps,
                             s.scalar_steps);
    } catch (const std::overflow_error &e) {
        PyErr_SetString(PyExc_OverflowError, e.what());
    } catch (const std::bad_alloc &) {
        PyErr_NoMemory();
    } catch (const std::exception &e) {
        PyErr_SetString(PyExc_ValueError, e.what());
    }
    return nullptr;
}
#endif
