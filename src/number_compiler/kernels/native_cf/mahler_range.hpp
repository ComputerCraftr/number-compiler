#ifndef NUMBER_COMPILER_MAHLER_RANGE_HPP
#define NUMBER_COMPILER_MAHLER_RANGE_HPP

#include <Python.h>
#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <limits>
#include <new>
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
    Word low, middle, high;
    explicit A192(U initial)
        : low(Word(initial)), middle(Word(initial >> 64U)), high(0) {}
    bool advance8(unsigned correction) {
        U low_sum = (6561 * U(low)) + correction;
        U middle_sum = (6561 * U(middle)) + (low_sum >> 64U);
        U high_sum = (6561 * U(high)) + (middle_sum >> 64U);
        if ((high_sum >> 72U) != 0U) {
            return false;
        }
        low = (Word(low_sum) >> 8U) | (Word(middle_sum) << 56U);
        middle = (Word(middle_sum) >> 8U) | (Word(high_sum) << 56U);
        high = Word(high_sum >> 8U);
        return true;
    }
    bool step(unsigned bit) {
        Word low_half = (low >> 1U) | (middle << 63U),
             middle_half = (middle >> 1U) | (high << 63U),
             high_half = high >> 1U;
        U low_sum = (3 * U(low_half)) + (U(2) * bit),
          middle_sum = (3 * U(middle_half)) + (low_sum >> 64U),
          high_sum = (3 * U(high_half)) + (middle_sum >> 64U);
        low = Word(low_sum);
        middle = Word(middle_sum);
        high = Word(high_sum);
        return (high_sum >> 64U) == 0;
    }
};
struct Solver {
    unsigned bits, depth, exit_limit, left_bits, right_bits;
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
    void charge(Word amount = 1) {
        if (amount > max_work - work) {
            throw Limit("Mahler range work budget exceeded");
        }
        work += amount;
    }
    static U pow3(unsigned amount) {
        U power = 1;
        while ((amount--) != 0U) {
            power *= 3;
        }
        return power;
    }
    // Newton inversion deliberately wraps modulo 2^128. Only the low depth bits
    // are used.
    static U inv3(unsigned amount) {
        U power = 1, position = pow3(amount);
        for (int index = 0; index < 7; ++index) {
            power *= 2 - (position * power);
        }
        return power;
    }
    // State d represents the upper bound knead_num[d] / 2^d.
    // A smaller bit resets to one. A matching bit advances the state.
    void setup_kneading(unsigned prefix_bits, const std::vector<U> &outlets) {
        const unsigned amount = std::max(left_bits, prefix_bits);
        knead_num[0] = 1;
        for (unsigned slot = 0; slot < amount; ++slot) {
            charge();
            ++kneading_setup;
            U scaled = 3 * knead_num[slot], bound = U(1) << (slot + 1);
            if (scaled == bound) {
                throw std::logic_error("ambiguous kneading boundary");
            }
            knead_flag[slot] = scaled > bound;
            knead_num[slot + 1] = scaled - (knead_flag[slot] ? bound : 0);
        }
        for (unsigned slot = 0; slot <= amount; ++slot) {
            charge();
            ++kneading_setup;
            if (slot <= left_bits) {
                left_outlets[slot] = knead_num[slot] << (left_bits - slot);
                auto it = std::lower_bound(ranks.begin(), ranks.end(),
                                           left_outlets[slot]);
                if (it == ranks.end() || *it != left_outlets[slot]) {
                    throw std::logic_error("foreign left kneading outlet");
                }
                left_rank[slot] = unsigned(it - ranks.begin());
            }
            if (slot <= prefix_bits) {
                right_outlets[slot] = knead_num[slot] << (prefix_bits - slot);
                auto it = std::lower_bound(outlets.begin(), outlets.end(),
                                           right_outlets[slot]);
                if (it == outlets.end() || *it != right_outlets[slot]) {
                    throw std::logic_error("foreign right kneading outlet");
                }
                right_rank[slot] = unsigned(it - outlets.begin());
            }
        }
    }

    // Both split widths are at most 45 after removing the masked suffix.
    // Save deferred right branches, including their charge on a failed cut.
    template <bool Kneading, class F>
    void visit(unsigned stop, const std::array<U, 46> &outlets, F &emit) {
        struct Branch {
            U coefficient, cutoff;
            unsigned state;
            bool admitted;
        };
        std::array<Branch, 45> pending;
        unsigned level = 0;
        Branch current{0, 1, 0, true};
        for (;;) {
            while (level < stop) {
                charge();
                const U bound = U(1) << (level + 1);
                const U triple = 3 * current.cutoff;
                const bool admit =
                    Kneading ? knead_flag[current.state] : triple > bound;
                const U base = 3 * current.coefficient;
                pending[level] = {
                    base + (U(1) << level),
                    !Kneading && admit ? triple - bound : 0,
                    current.state + 1,
                    admit,
                };
                ++level;
                current = {
                    base,
                    Kneading ? 0 : std::min(triple, bound),
                    admit ? 0 : current.state + 1,
                    true,
                };
            }
            if constexpr (Kneading) {
                emit(current.coefficient, outlets[current.state],
                     current.state);
            } else {
                emit(current.coefficient, current.cutoff);
            }
            for (;;) {
                if (level == 0) {
                    return;
                }
                --level;
                // A deferred right branch always has positive state. Zero marks
                // a completed branch.
                if (pending[level].state == 0) {
                    continue;
                }
                charge();
                if (pending[level].admitted) {
                    current = pending[level];
                    pending[level].state = 0;
                    ++level;
                    break;
                }
            }
        }
    }
    template <class F>
    void walk_masked(unsigned stop, const std::array<U, 46> &outlets, F &emit) {
        if (use_kneading) {
            visit<true>(stop, outlets, emit);
        } else {
            auto rational = [&](U coefficient, U numerator) {
                emit(coefficient, numerator, 0U);
            };
            visit<false>(stop, outlets, rational);
        }
    }
    void build_atlas() {
        charge(2048);
        atlas_setup = 2048;
        for (unsigned residue = 0; residue < 256; ++residue) {
            unsigned cursor = residue, coefficient = 0, numerator = 1;
            for (unsigned index = 0; index < 8; ++index) {
                const unsigned bit = cursor & 1U;
                coefficient = (3 * coefficient) + (bit << index);
                cursor = ((3 * cursor) + bit) >> 1U;
                if (numerator != 0U) {
                    const unsigned den = 1U << (index + 1),
                                   scaled = 3 * numerator;
                    numerator = (bit != 0U) && scaled <= den
                                    ? 0
                                    : std::min(den, scaled - (bit * den));
                }
            }
            atlas[residue] = {coefficient, numerator};
        }
    }
    unsigned exit_at(U inlet, U numerator) {
        A192 integer(inlet);
        unsigned denominator = left_bits, tick = left_bits + 1;
        // Keep short windows scalar. Selection is independent of the work cap.
        if ((atlas_setup == 0U) && scalar_steps >= 16384 && right_bits >= 8) {
            build_atlas();
        }
        while ((atlas_setup != 0U) && denominator + 16 < 125 &&
               tick + 7 <= exit_limit) {
            charge();
            ++atlas_probes;
            const auto entry = atlas[integer.low & 255U];
            // The fractional coordinate is twice the physical fraction.
            U scaled_inlet = 6561 * numerator, debt = U(entry.correction)
                                                      << (denominator + 1);
            // Localize the first exit from the unchanged inlet on rejection.
            if ((entry.cap == 0U) || scaled_inlet <= debt) {
                break;
            }
            U scaled = scaled_inlet - debt, top = U(entry.cap) << denominator;
            if (scaled >= top) {
                numerator = entry.cap;
                denominator = 8;
            } else {
                numerator = scaled;
                denominator += 8;
            }
            while ((denominator != 0U) && ((numerator & 1U) == 0U)) {
                numerator >>= 1U;
                --denominator;
            }
            if (!integer.advance8(entry.correction)) {
                throw std::overflow_error(
                    "Mahler integer continuation overflow");
            }
            ++atlas_jumps;
            tick += 8;
        }
        while (tick <= exit_limit) {
            charge();
            ++scalar_steps;
            if (denominator >= 125) {
                throw std::overflow_error(
                    "Mahler fractional precision overflow");
            }
            U lim = U(1) << (denominator + 1);
            unsigned bit = unsigned(integer.low & 1U);
            U scaled = 3 * numerator;
            if ((bit != 0U) && scaled <= lim) {
                return tick;
            }
            if (bit != 0U) {
                scaled -= lim;
            }
            if (scaled >= lim) {
                numerator = 1;
                denominator = 0;
            } else {
                numerator = scaled;
                ++denominator;
            }
            if (!integer.step(bit)) {
                throw std::overflow_error(
                    "Mahler integer continuation overflow");
            }
            ++tick;
        }
        return 0;
    }
    Solver(unsigned width, unsigned height, unsigned stop, Word cap,
           bool masked = false)
        : bits(width), depth(height), exit_limit(stop),
          left_bits(masked ? (height - 6) / 2 : height / 2),
          right_bits(height - left_bits), max_work(cap),
          mask((U(1) << height) - 1), il(inv3(left_bits)), ir(inv3(height)),
          pk(pow3(left_bits)), pr(pow3(right_bits)), R(Word(1) << right_bits),
          Q(Word(1) << (width - left_bits)) {}
    static std::vector<U> greedy_ladder(unsigned width) {
        std::vector<U> out{U(1) << width};
        U numerator = 1;
        for (unsigned slot = 1; slot <= width; ++slot) {
            U denominator = U(1) << slot;
            numerator *= 3;
            if (numerator > denominator) {
                numerator -= denominator;
            }
            out.push_back(numerator << (width - slot));
        }
        std::sort(out.begin(), out.end());
        out.erase(std::unique(out.begin(), out.end()), out.end());
        return out;
    }
    void prepare_ranks() {
        ranks = greedy_ladder(left_bits);
        if (ranks.size() > 256) {
            throw std::overflow_error("Mahler rank overflow");
        }
        for (U scaled : ranks) {
            thresholds.push_back(((pr * scaled) - 1) >> (left_bits + 1));
        }
    }
    Word pack(U coefficient) const {
        Word key = Word(ir * coefficient) & (R - 1);
        auto rank = std::lower_bound(thresholds.begin(), thresholds.end(),
                                     coefficient) -
                    thresholds.begin();
        if (std::size_t(rank) >= ranks.size()) {
            throw std::logic_error("right cutoff outside rank domain");
        }
        return (key << 8U) | Word(rank);
    }
    Word rank_for(U cutoff) const {
        auto it = std::lower_bound(ranks.begin(), ranks.end(), cutoff);
        if (it == ranks.end() || *it != cutoff) {
            throw std::logic_error("foreign left cutoff");
        }
        return Word(it - ranks.begin());
    }
    void accept(Word entry, Word rank, U residue, U coefficient, U u0) {
        ++raw;
        if ((entry & 255U) > rank) {
            return;
        }
        U seed = (residue - (U(entry >> 8U) << left_bits)) & mask;
        if (seed == 0U) {
            return;
        }
        if (seed >= (U(1) << bits)) {
            throw std::logic_error("seed range mismatch");
        }
        ++positive;
        U next_inlet = ((pk * seed) + coefficient) >> left_bits;
        unsigned out = exit_at(next_inlet, u0);
        if (out == 0U) {
            ++unresolved;
            return;
        }
        if (out <= depth) {
            throw std::logic_error("early first exit");
        }
        if ((first == 0U) || out < first) {
            first = out;
        }
        if (out > last || (out == last && Word(seed) < last_seed)) {
            last = out;
            last_seed = Word(seed);
        }
    }
    Word count_words(unsigned amount) {
        std::array<Word, 46> sizes{};
        std::array<unsigned, 46> resets{};
        unsigned count = 0;
        U upper = 1;
        sizes[0] = 1;
        for (unsigned step = 1; step <= amount; ++step) {
            charge();
            upper *= 3;
            U scale = U(1) << step;
            if (upper > scale) {
                resets[count++] = step;
                upper -= scale;
            }
            Word total = 1;
            for (unsigned index = 0; index < count; ++index) {
                charge();
                const Word term = sizes[step - resets[index]];
                if (term > max_work - total) {
                    throw Limit("right prefix count exceeds budget");
                }
                total += term;
            }
            sizes[step] = total;
        }
        return sizes[amount];
    }
    void run_masked(Word expected) {
        const unsigned prefix_bits = right_bits - 6, lowbits = bits - left_bits,
                       slab_bits = depth - bits - 6;
        const Word slab = (Word(1) << slab_bits) - 1,
                   pmask = (Word(1) << (depth - bits)) - 1;
        const std::size_t slabs = std::size_t(1) << slab_bits;
        if ((expected == 0U) || expected > max_work || slabs > max_work) {
            throw Limit("masked range workspace exceeds budget");
        }
        if (count_words(prefix_bits) != expected) {
            throw std::invalid_argument("incorrect right prefix count");
        }
        prepare_ranks();
        charge((3 * slabs) + 1);
        std::vector<Word> left_mask(slabs, 0), hit_mask(slabs, 0);
        std::vector<std::uint32_t> prefix(slabs + 1, 0);
        auto mark = [&](U coefficient, U, unsigned) {
            charge(2);
            U residue = (-il * coefficient) & mask;
            Word position = Word(residue >> bits);
            left_mask[position & slab] |= Word(1) << (position >> slab_bits);
            position = (position - 1) & pmask;
            left_mask[position & slab] |= Word(1) << (position >> slab_bits);
        };
        charge(2ULL * (prefix_bits + 1));
        auto outlets = greedy_ladder(prefix_bits);
        use_kneading = expected >= 1000;
        if (use_kneading) {
            setup_kneading(prefix_bits, outlets);
        }
        walk_masked(left_bits, left_outlets, mark);
        std::vector<Word> suffix_masks(outlets.size(), 0);
        std::array<U, 64> suffix{};
        Word seen = 0;
        unsigned suffix_count = 0;
        auto six = [&](U coefficient, U) {
            Word delta = Word(ir * coefficient) & 63U;
            if (seen & (Word(1) << delta)) {
                throw std::logic_error("duplicate suffix");
            }
            seen |= Word(1) << delta;
            suffix[delta] = coefficient;
            ++suffix_count;
            for (std::size_t index = 0; index < outlets.size(); ++index) {
                charge();
                if ((coefficient << (prefix_bits + 1)) < 729 * outlets[index]) {
                    suffix_masks[index] |= Word(1) << delta;
                }
            }
        };
        visit<false>(6, left_outlets, six);
        const std::size_t capacity = expected > max_work / suffix_count
                                         ? max_work
                                         : expected * suffix_count;
        charge();
        table.reserve(capacity);
        auto add_prefix = [&](U coefficient, U u0, unsigned state) {
            charge();
            if (++right_prefixes > expected) {
                throw std::invalid_argument("incorrect right prefix count");
            }
            std::size_t outlet_index;
            if (use_kneading) {
                outlet_index = right_rank[state];
            } else {
                const auto oi =
                    std::lower_bound(outlets.begin(), outlets.end(), u0);
                if (oi == outlets.end() || *oi != u0) {
                    throw std::logic_error("foreign right cutoff");
                }
                outlet_index = std::size_t(oi - outlets.begin());
            }
            U c0 = 729 * coefficient;
            Word base = Word(ir * c0) & (R - 1),
                 bucket = (base >> lowbits) & slab, top = base >> prefix_bits;
            Word live = left_mask[bucket] &
                        std::rotl(suffix_masks[outlet_index], int(top));
            hit_mask[bucket] |= live;
            while (live) {
                charge();
                unsigned target = unsigned(std::countr_zero(live));
                live &= live - 1;
                unsigned delta = (target - top) & 63U;
                U full = c0 + (suffix[delta] << prefix_bits);
                Word key = Word(ir * full) & (R - 1);
                if ((key >> prefix_bits) != target) {
                    throw std::logic_error("suffix phase mismatch");
                }
                if (table.size() >= capacity) {
                    throw Limit("masked record capacity exceeded");
                }
                table.push_back(pack(full));
                ++right;
            }
        };
        walk_masked(prefix_bits, right_outlets, add_prefix);
        if (right_prefixes != expected) {
            throw std::invalid_argument("incorrect right prefix count");
        }
        for (std::size_t index = 0; index < slabs; ++index) {
            charge();
            prefix[index + 1] =
                prefix[index] + unsigned(std::popcount(hit_mask[index]));
        }
        occupied_buckets = prefix.back();
        const auto none = std::numeric_limits<std::uint32_t>::max();
        charge(occupied_buckets + table.size());
        std::vector<std::uint32_t> head(occupied_buckets, none),
            next(table.size(), none);
        auto address = [&](Word position) {
            Word bucket_index = position & slab;
            unsigned top = unsigned(position >> slab_bits);
            Word lower = top ? ((Word(1) << top) - 1) : 0;
            return prefix[bucket_index] +
                   unsigned(std::popcount(hit_mask[bucket_index] & lower));
        };
        for (std::size_t index = 0; index < table.size(); ++index) {
            charge();
            Word position = (table[index] >> 8U) >> lowbits;
            auto slot = address(position);
            if (slot >= head.size()) {
                throw std::logic_error("foreign bucket");
            }
            next[index] = head[slot];
            head[slot] = std::uint32_t(index);
        }
        // Include unused reserved record capacity and the fixed suffix array.
        scratch_bytes =
            (2 * slabs * sizeof(Word)) + ((slabs + 1) * sizeof(std::uint32_t)) +
            (table.capacity() * sizeof(Word)) +
            (head.capacity() * sizeof(std::uint32_t)) +
            (next.capacity() * sizeof(std::uint32_t)) + sizeof(suffix) +
            (use_kneading ? sizeof(knead_num) + sizeof(knead_flag) +
                                sizeof(left_outlets) + sizeof(right_outlets) +
                                sizeof(left_rank) + sizeof(right_rank)
                          : 0) +
            (outlets.capacity() * sizeof(U)) +
            (suffix_masks.capacity() * sizeof(Word));
        auto consume = [&](U coefficient, U u0, unsigned state) {
            ++left;
            Word rank = use_kneading ? left_rank[state] : rank_for(u0);
            U residue = (-il * coefficient) & mask;
            Word upper_key = Word(residue >> left_bits),
                 lower_key = (upper_key - Q + 1) & (R - 1);
            auto range = [&](Word lo, Word hi) {
                for (Word position = lo >> lowbits; position <= hi >> lowbits;
                     ++position) {
                    charge();
                    Word bucket_index = position & slab;
                    unsigned top = unsigned(position >> slab_bits);
                    if (!(hit_mask[bucket_index] & (Word(1) << top))) {
                        continue;
                    }
                    for (auto index = head[address(position)]; index != none;
                         index = next[index]) {
                        charge();
                        ++inspections;
                        Word scaled = table[index], key = scaled >> 8U;
                        if (key < lo || key > hi) {
                            continue;
                        }
                        accept(scaled, rank, residue, coefficient, u0);
                    }
                }
            };
            if (lower_key <= upper_key) {
                range(lower_key, upper_key);
            } else {
                range(lower_key, R - 1);
                range(0, upper_key);
            }
        };
        walk_masked(left_bits, left_outlets, consume);
    }
    void run(Word expected) {
        prepare_ranks();
        // Capacity is preflighted by the greedy cylinder recurrence. Verify
        // both bounds while filling, without walking the right tree twice.
        if ((expected == 0U) || expected > max_work) {
            throw std::invalid_argument("invalid right capacity");
        }
        table.reserve(expected);
        auto add = [&](U coefficient, U) {
            if (right >= expected) {
                throw std::invalid_argument("incorrect right word count");
            }
            ++right;
            table.push_back(pack(coefficient));
        };
        visit<false>(right_bits, left_outlets, add);
        if (right != expected) {
            throw std::invalid_argument("incorrect right word count");
        }
        std::sort(table.begin(), table.end());
        // A high-byte directory narrows binary search on larger sorted windows.
        std::array<unsigned, 257> start{};
        const bool bucket = right >= 4096;
        const unsigned shift = right_bits > 8 ? right_bits - 8 : 0;
        if (bucket) {
            unsigned cursor = 0;
            for (unsigned index = 0; index < 256; ++index) {
                charge();
                while (cursor < right &&
                       (table[cursor] >> (shift + 8)) < index) {
                    ++cursor;
                }
                start[index] = cursor;
            }
            start[256] = unsigned(right);
        }
        auto bound = [&](Word key) {
            if (key == R) {
                return table.end();
            }
            auto begin = table.begin(), end = table.end();
            if (bucket) {
                unsigned index = unsigned(key >> shift);
                begin += start[index];
                end = table.begin() + start[index + 1];
            }
            return std::lower_bound(begin, end, key << 8U);
        };
        auto consume = [&](U coefficient, U u0) {
            ++left;
            Word rank = rank_for(u0);
            U residue = (-il * coefficient) & mask;
            Word upper_key = Word(residue >> left_bits),
                 lower_key = (upper_key - Q + 1) & (R - 1);
            auto range = [&](Word lo, Word hi) {
                charge();
                auto cursor = bound(lo), finish = bound(hi + 1);
                for (; cursor != finish; ++cursor) {
                    charge();
                    accept(*cursor, rank, residue, coefficient, u0);
                }
            };
            if (lower_key <= upper_key) {
                range(lower_key, upper_key);
            } else {
                range(lower_key, R - 1);
                range(0, upper_key);
            }
        };
        visit<false>(left_bits, left_outlets, consume);
    }
};
} // namespace mahler_range_detail
static PyObject *mahler_range(PyObject * /*unused*/, PyObject *args) {
    if (PyTuple_GET_SIZE(args) != 5 && PyTuple_GET_SIZE(args) != 6) {
        PyErr_SetString(PyExc_TypeError,
                        "expected five bounds and optional mask width");
        return nullptr;
    }
    unsigned long bounds[5];
    for (int index = 0; index < 5; ++index) {
        PyObject *item = PyTuple_GET_ITEM(args, index);
        if (!PyLong_CheckExact(item)) {
            PyErr_SetString(PyExc_TypeError, "expected exact integer bounds");
            return nullptr;
        }
        bounds[index] = PyLong_AsUnsignedLong(item);
        if (PyErr_Occurred() != nullptr) {
            return nullptr;
        }
        if (bounds[index] > 1000000) {
            PyErr_SetString(PyExc_ValueError, "Mahler bound out of range");
            return nullptr;
        }
    }
    const bool masked = PyTuple_GET_SIZE(args) == 6;
    if (masked) {
        PyObject *item = PyTuple_GET_ITEM(args, 5);
        if (!PyLong_CheckExact(item) || PyLong_AsLong(item) != 6 ||
            (PyErr_Occurred() != nullptr)) {
            if (PyErr_Occurred() == nullptr) {
                PyErr_SetString(PyExc_ValueError, "mask width must be six");
            }
            return nullptr;
        }
    }
    const unsigned bits = unsigned(bounds[0]), depth = unsigned(bounds[1]),
                   exit_limit = unsigned(bounds[2]);
    const unsigned long long max_work = bounds[3], right_count = bounds[4];
    const unsigned split = masked && depth >= 6 ? (depth - 6) / 2 : depth / 2;
    if (depth < 2 || depth > 90 || bits < split || bits > depth || bits > 56 ||
        exit_limit > 190 || (max_work == 0U) || exit_limit < depth ||
        right_count > max_work || depth - split >= 64 ||
        right_count > (1ULL << (depth - split)) ||
        (masked && (depth < 8 || depth < bits + 6 || depth - bits - 6 > 22 ||
                    depth - split < 6))) {
        PyErr_SetString(PyExc_ValueError, "invalid Mahler range bounds");
        return nullptr;
    }
    try {
        mahler_range_detail::Solver solver(bits, depth, exit_limit, max_work,
                                           masked);
        if (masked) {
            solver.run_masked(right_count);
        } else {
            solver.run(right_count);
        }
        if (masked) {
            return Py_BuildValue(
                "(KKKKKKKKKKKKKKKKKK)", solver.positive, solver.raw,
                solver.left, solver.right, solver.first, solver.last,
                solver.last_seed, solver.unresolved, solver.work,
                solver.atlas_setup, solver.atlas_probes, solver.atlas_jumps,
                solver.scalar_steps, solver.right_prefixes, solver.inspections,
                solver.occupied_buckets, solver.scratch_bytes,
                solver.kneading_setup);
        }
        return Py_BuildValue(
            "(KKKKKKKKKKKKK)", solver.positive, solver.raw, solver.left,
            solver.right, solver.first, solver.last, solver.last_seed,
            solver.unresolved, solver.work, solver.atlas_setup,
            solver.atlas_probes, solver.atlas_jumps, solver.scalar_steps);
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
    } catch (const std::overflow_error &error) {
        PyErr_SetString(PyExc_OverflowError, error.what());
    } catch (const std::bad_alloc &) {
        PyErr_NoMemory();
    } catch (const std::exception &error) {
        PyErr_SetString(PyExc_ValueError, error.what());
    }
    return nullptr;
}
#endif
