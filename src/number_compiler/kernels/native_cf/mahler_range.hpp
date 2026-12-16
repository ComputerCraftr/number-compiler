#ifndef NUMBER_COMPILER_MAHLER_RANGE_HPP
#define NUMBER_COMPILER_MAHLER_RANGE_HPP

#include <Python.h>
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <limits>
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
        if (z >> 72)
            return false;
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
    struct AtlasEntry {
        unsigned correction, cap;
    };
    static_assert(sizeof(AtlasEntry) == 8);
    std::array<AtlasEntry, 256> atlas;
    Word atlas_setup = 0, atlas_probes = 0, atlas_jumps = 0, scalar_steps = 0;
    Word right_prefixes = 0, inspections = 0, occupied_buckets = 0,
         scratch_bytes = 0, kneading_setup = 0;
    std::array<U, 46> knead_num;
    std::array<bool, 46> knead_flag;
    std::array<U, 46> left_outlets, right_outlets;
    std::array<unsigned, 46> left_rank, right_rank;
    bool use_kneading = false;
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
    // State d represents the upper bound knead_num[d] / 2^d.
    // A smaller bit resets to one. A matching bit advances the state.
    void setup_kneading(unsigned f, const std::vector<U> &outlets) {
        const unsigned n = std::max(k, f);
        knead_num[0] = 1;
        for (unsigned j = 0; j < n; ++j) {
            charge();
            ++kneading_setup;
            U v = 3 * knead_num[j], bound = U(1) << (j + 1);
            if (v == bound)
                throw std::logic_error("ambiguous kneading boundary");
            knead_flag[j] = v > bound;
            knead_num[j + 1] = v - (knead_flag[j] ? bound : 0);
        }
        for (unsigned j = 0; j <= n; ++j) {
            charge();
            ++kneading_setup;
            if (j <= k) {
                left_outlets[j] = knead_num[j] << (k - j);
                auto it = std::lower_bound(ranks.begin(), ranks.end(),
                                           left_outlets[j]);
                if (it == ranks.end() || *it != left_outlets[j])
                    throw std::logic_error("foreign left kneading outlet");
                left_rank[j] = unsigned(it - ranks.begin());
            }
            if (j <= f) {
                right_outlets[j] = knead_num[j] << (f - j);
                auto it = std::lower_bound(outlets.begin(), outlets.end(),
                                           right_outlets[j]);
                if (it == outlets.end() || *it != right_outlets[j])
                    throw std::logic_error("foreign right kneading outlet");
                right_rank[j] = unsigned(it - outlets.begin());
            }
        }
    }
    template <class F>
    void walk_kneading(unsigned i, unsigned stop, U c, unsigned state,
                       const std::array<U, 46> &outlets, F &emit) {
        if (i == stop) {
            emit(c, outlets[state], state);
            return;
        }
        charge();
        walk_kneading(i + 1, stop, 3 * c, knead_flag[state] ? 0 : state + 1,
                      outlets, emit);
        charge();
        if (knead_flag[state])
            walk_kneading(i + 1, stop, 3 * c + (U(1) << i), state + 1, outlets,
                          emit);
    }
    template <class F>
    void walk_masked(unsigned stop, const std::array<U, 46> &outlets, F &emit) {
        if (use_kneading)
            walk_kneading(0, stop, 0, 0, outlets, emit);
        else {
            auto rational = [&](U c, U u) { emit(c, u, 0U); };
            walk(0, stop, 0, 1, rational);
        }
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
    Solver(unsigned b, unsigned h, unsigned e, Word cap, bool masked = false)
        : bits(b), depth(h), exit_limit(e), k(masked ? (h - 6) / 2 : h / 2),
          r(h - k), max_work(cap), mask((U(1) << h) - 1), il(inv3(k)),
          ir(inv3(h)), pk(pow3(k)), pr(pow3(r)), R(Word(1) << r),
          Q(Word(1) << (b - k)) {}
    static std::vector<U> greedy_ladder(unsigned width) {
        std::vector<U> out{U(1) << width};
        U u = 1;
        for (unsigned j = 1; j <= width; ++j) {
            U d = U(1) << j;
            u *= 3;
            if (u > d)
                u -= d;
            out.push_back(u << (width - j));
        }
        std::sort(out.begin(), out.end());
        out.erase(std::unique(out.begin(), out.end()), out.end());
        return out;
    }
    void prepare_ranks() {
        ranks = greedy_ladder(k);
        if (ranks.size() > 256)
            throw std::overflow_error("Mahler rank overflow");
        for (U v : ranks)
            thresholds.push_back((pr * v - 1) >> (k + 1));
    }
    Word pack(U c) const {
        Word key = Word(ir * c) & (R - 1);
        auto rank = std::lower_bound(thresholds.begin(), thresholds.end(), c) -
                    thresholds.begin();
        if (std::size_t(rank) >= ranks.size())
            throw std::logic_error("right cutoff outside rank domain");
        return (key << 8) | Word(rank);
    }
    Word rank_for(U cutoff) const {
        auto it = std::lower_bound(ranks.begin(), ranks.end(), cutoff);
        if (it == ranks.end() || *it != cutoff)
            throw std::logic_error("foreign left cutoff");
        return Word(it - ranks.begin());
    }
    void accept(Word entry, Word rank, U X, U c, U u0) {
        ++raw;
        if ((entry & 255) > rank)
            return;
        U seed = (X - (U(entry >> 8) << k)) & mask;
        if (!seed)
            return;
        if (seed >= (U(1) << bits))
            throw std::logic_error("seed range mismatch");
        ++positive;
        U t = (pk * seed + c) >> k;
        unsigned out = exit_at(t, u0);
        if (!out) {
            ++unresolved;
            return;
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
    Word count_words(unsigned n) {
        std::array<Word, 46> sizes{};
        std::array<unsigned, 46> resets{};
        unsigned count = 0;
        U upper = 1;
        sizes[0] = 1;
        for (unsigned step = 1; step <= n; ++step) {
            charge();
            upper *= 3;
            U scale = U(1) << step;
            if (upper > scale) {
                resets[count++] = step;
                upper -= scale;
            }
            Word total = 1;
            for (unsigned i = 0; i < count; ++i) {
                charge();
                const Word term = sizes[step - resets[i]];
                if (term > max_work - total)
                    throw Limit("right prefix count exceeds budget");
                total += term;
            }
            sizes[step] = total;
        }
        return sizes[n];
    }
    void run_masked(Word expected) {
        const unsigned f = r - 6, lowbits = bits - k, g = depth - bits - 6;
        const Word slab = (Word(1) << g) - 1,
                   pmask = (Word(1) << (depth - bits)) - 1;
        const std::size_t slabs = std::size_t(1) << g;
        if (!expected || expected > max_work || slabs > max_work)
            throw Limit("masked range workspace exceeds budget");
        if (count_words(f) != expected)
            throw std::invalid_argument("incorrect right prefix count");
        prepare_ranks();
        charge(3 * slabs + 1);
        std::vector<Word> left_mask(slabs, 0), hit_mask(slabs, 0);
        std::vector<std::uint32_t> prefix(slabs + 1, 0);
        auto mark = [&](U c, U, unsigned) {
            charge(2);
            U X = (-il * c) & mask;
            Word p = Word(X >> bits);
            left_mask[p & slab] |= Word(1) << (p >> g);
            p = (p - 1) & pmask;
            left_mask[p & slab] |= Word(1) << (p >> g);
        };
        charge(2 * (f + 1));
        auto outlets = greedy_ladder(f);
        use_kneading = expected >= 1000;
        if (use_kneading)
            setup_kneading(f, outlets);
        walk_masked(k, left_outlets, mark);
        std::vector<Word> suffix_masks(outlets.size(), 0);
        std::array<U, 64> suffix{};
        Word seen = 0;
        unsigned suffix_count = 0;
        auto six = [&](U c, U) {
            Word delta = Word(ir * c) & 63;
            if (seen & (Word(1) << delta))
                throw std::logic_error("duplicate suffix");
            seen |= Word(1) << delta;
            suffix[delta] = c;
            ++suffix_count;
            for (std::size_t i = 0; i < outlets.size(); ++i) {
                charge();
                if ((c << (f + 1)) < 729 * outlets[i])
                    suffix_masks[i] |= Word(1) << delta;
            }
        };
        walk(0, 6, 0, 1, six);
        const std::size_t capacity = expected > max_work / suffix_count
                                         ? max_work
                                         : expected * suffix_count;
        charge();
        table.reserve(capacity);
        auto add_prefix = [&](U c, U u0, unsigned state) {
            charge();
            if (++right_prefixes > expected)
                throw std::invalid_argument("incorrect right prefix count");
            std::size_t outlet_index;
            if (use_kneading)
                outlet_index = right_rank[state];
            else {
                const auto oi =
                    std::lower_bound(outlets.begin(), outlets.end(), u0);
                if (oi == outlets.end() || *oi != u0)
                    throw std::logic_error("foreign right cutoff");
                outlet_index = std::size_t(oi - outlets.begin());
            }
            U c0 = 729 * c;
            Word base = Word(ir * c0) & (R - 1),
                 bucket = (base >> lowbits) & slab, top = base >> f;
            Word live = left_mask[bucket] &
                        std::rotl(suffix_masks[outlet_index], int(top));
            hit_mask[bucket] |= live;
            while (live) {
                charge();
                unsigned target = std::countr_zero(live);
                live &= live - 1;
                unsigned delta = (target - top) & 63;
                U full = c0 + (suffix[delta] << f);
                Word key = Word(ir * full) & (R - 1);
                if ((key >> f) != target)
                    throw std::logic_error("suffix phase mismatch");
                if (table.size() >= capacity)
                    throw Limit("masked record capacity exceeded");
                table.push_back(pack(full));
                ++right;
            }
        };
        walk_masked(f, right_outlets, add_prefix);
        if (right_prefixes != expected)
            throw std::invalid_argument("incorrect right prefix count");
        for (std::size_t i = 0; i < slabs; ++i) {
            charge();
            prefix[i + 1] = prefix[i] + std::popcount(hit_mask[i]);
        }
        occupied_buckets = prefix.back();
        const auto none = std::numeric_limits<std::uint32_t>::max();
        charge(occupied_buckets + table.size());
        std::vector<std::uint32_t> head(occupied_buckets, none),
            next(table.size(), none);
        auto address = [&](Word p) {
            Word b = p & slab;
            unsigned top = unsigned(p >> g);
            Word lower = top ? ((Word(1) << top) - 1) : 0;
            return prefix[b] + std::popcount(hit_mask[b] & lower);
        };
        for (std::size_t i = 0; i < table.size(); ++i) {
            charge();
            Word p = (table[i] >> 8) >> lowbits;
            auto j = address(p);
            if (j >= head.size())
                throw std::logic_error("foreign bucket");
            next[i] = head[j];
            head[j] = std::uint32_t(i);
        }
        // Include unused reserved record capacity and the fixed suffix array.
        scratch_bytes = Word(
            2 * slabs * sizeof(Word) + (slabs + 1) * sizeof(std::uint32_t) +
            table.capacity() * sizeof(Word) +
            head.capacity() * sizeof(std::uint32_t) +
            next.capacity() * sizeof(std::uint32_t) + sizeof(suffix) +
            (use_kneading ? sizeof(knead_num) + sizeof(knead_flag) +
                                sizeof(left_outlets) + sizeof(right_outlets) +
                                sizeof(left_rank) + sizeof(right_rank)
                          : 0) +
            outlets.capacity() * sizeof(U) +
            suffix_masks.capacity() * sizeof(Word));
        auto consume = [&](U c, U u0, unsigned state) {
            ++left;
            Word rank = use_kneading ? left_rank[state] : rank_for(u0);
            U X = (-il * c) & mask;
            Word h = Word(X >> k), s = (h - Q + 1) & (R - 1);
            auto range = [&](Word lo, Word hi) {
                for (Word p = lo >> lowbits; p <= hi >> lowbits; ++p) {
                    charge();
                    Word b = p & slab;
                    unsigned top = unsigned(p >> g);
                    if (!(hit_mask[b] & (Word(1) << top)))
                        continue;
                    for (auto i = head[address(p)]; i != none; i = next[i]) {
                        charge();
                        ++inspections;
                        Word v = table[i], key = v >> 8;
                        if (key < lo || key > hi)
                            continue;
                        accept(v, rank, X, c, u0);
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
        walk_masked(k, left_outlets, consume);
    }
    void run(Word expected) {
        prepare_ranks();
        // Capacity is preflighted by the greedy cylinder recurrence. Verify
        // both bounds while filling, without walking the right tree twice.
        if (!expected || expected > max_work)
            throw std::invalid_argument("invalid right capacity");
        table.reserve(expected);
        auto add = [&](U c, U) {
            if (right >= expected)
                throw std::invalid_argument("incorrect right word count");
            ++right;
            table.push_back(pack(c));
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
            Word rank = rank_for(u0);
            U X = (-il * c) & mask;
            Word h = Word(X >> k), s = (h - Q + 1) & (R - 1);
            auto range = [&](Word lo, Word hi) {
                charge();
                auto a = bound(lo), b = bound(hi + 1);
                for (; a != b; ++a) {
                    charge();
                    accept(*a, rank, X, c, u0);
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
    if (PyTuple_GET_SIZE(args) != 5 && PyTuple_GET_SIZE(args) != 6) {
        PyErr_SetString(PyExc_TypeError,
                        "expected five bounds and optional mask width");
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
    const bool masked = PyTuple_GET_SIZE(args) == 6;
    if (masked) {
        PyObject *item = PyTuple_GET_ITEM(args, 5);
        if (!PyLong_CheckExact(item) || PyLong_AsLong(item) != 6 ||
            PyErr_Occurred()) {
            if (!PyErr_Occurred())
                PyErr_SetString(PyExc_ValueError, "mask width must be six");
            return nullptr;
        }
    }
    const unsigned bits = bounds[0], depth = bounds[1], exit_limit = bounds[2];
    const unsigned long long max_work = bounds[3], right_count = bounds[4];
    const unsigned split = masked && depth >= 6 ? (depth - 6) / 2 : depth / 2;
    if (depth < 2 || depth > 90 || bits < split || bits > depth || bits > 56 ||
        exit_limit > 190 || !max_work || exit_limit < depth ||
        right_count > max_work || depth - split >= 64 ||
        right_count > (1ULL << (depth - split)) ||
        (masked && (depth < 8 || depth < bits + 6 || depth - bits - 6 > 22 ||
                    depth - split < 6))) {
        PyErr_SetString(PyExc_ValueError, "invalid Mahler range bounds");
        return nullptr;
    }
    try {
        mahler_range_detail::Solver s(bits, depth, exit_limit, max_work,
                                      masked);
        if (masked)
            s.run_masked(right_count);
        else
            s.run(right_count);
        if (masked)
            return Py_BuildValue(
                "(KKKKKKKKKKKKKKKKKK)", s.positive, s.raw, s.left, s.right,
                s.first, s.last, s.last_seed, s.unresolved, s.work,
                s.atlas_setup, s.atlas_probes, s.atlas_jumps, s.scalar_steps,
                s.right_prefixes, s.inspections, s.occupied_buckets,
                s.scratch_bytes, s.kneading_setup);
        return Py_BuildValue("(KKKKKKKKKKKKK)", s.positive, s.raw, s.left,
                             s.right, s.first, s.last, s.last_seed,
                             s.unresolved, s.work, s.atlas_setup,
                             s.atlas_probes, s.atlas_jumps, s.scalar_steps);
    } catch (const mahler_range_detail::Limit &error) {
        // Resolve the public exception only on refusal. Invalid input and
        // arithmetic overflow keep their distinct Python exception types.
        PyObject *module =
            PyImport_ImportModule("number_compiler.resources.budget_exhausted");
        if (module == nullptr) {
            return nullptr;
        }
        PyObject *limit = PyObject_GetAttrString(module, "BudgetExhausted");
        Py_DECREF(module);
        if (limit != nullptr) {
            PyErr_SetString(limit, error.what());
            Py_DECREF(limit);
        }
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
