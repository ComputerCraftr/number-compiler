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
constexpr int kBoundsCount = 5;
constexpr int kMaskedArgCount = 6;
constexpr int kWordBytes = 8;
constexpr int kAtlasEntryBytes = 8;
constexpr int kInverseIterations = 7;
constexpr int kMinimumMaskedDepth = 8;
constexpr int kSuffixBits = 6;
constexpr int kAtlasLastStep = 7;
constexpr int kOctetBits = 8;
constexpr unsigned kOctetBitsU = 8U;
constexpr int kAtlasPrecisionHeadroom = 16;
constexpr int kMaxSlabBits = 22;
constexpr int kMaxSplitBits = 45;
constexpr int kSplitSlots = 46;
constexpr int kMaxInputBits = 56;
constexpr unsigned kWordMinusOctetBits = 56U;
constexpr unsigned kWordLastBitU = 63U;
constexpr int kWordBits = 64;
constexpr unsigned kWordBitsU = 64U;
constexpr unsigned kHighSumBitsU = 72U;
constexpr int kMaxDepth = 90;
constexpr int kMaxFractionBits = 125;
constexpr int kMaxExitLimit = 190;
constexpr unsigned kByteMaskU = 255U;
constexpr int kByteValues = 256;
constexpr int kPowerThreeSix = 729;
constexpr int kKneadingThreshold = 1000;
constexpr int kAtlasWork = 2048;
constexpr int kPowerThreeEight = 6561;
constexpr int kAtlasStepThreshold = 16384;
constexpr int kMaxPublicBound = 1000000;
using U = __uint128_t;
using Word = unsigned long long;
static_assert(sizeof(Word) == kWordBytes);
struct Limit : std::runtime_error {
    using std::runtime_error::runtime_error;
};
struct A192 {
    Word low, middle, high;
    explicit A192(U initial)
        : low(Word(initial)), middle(Word(initial >> kWordBitsU)), high(0) {}
    bool advance8(unsigned correction) {
        U low_sum = (kPowerThreeEight * U(low)) + correction;
        U middle_sum = (kPowerThreeEight * U(middle)) + (low_sum >> kWordBitsU);
        U high_sum = (kPowerThreeEight * U(high)) + (middle_sum >> kWordBitsU);
        if ((high_sum >> kHighSumBitsU) != 0U) {
            return false;
        }
        low = (Word(low_sum) >> kOctetBitsU) |
              (Word(middle_sum) << kWordMinusOctetBits);
        middle = (Word(middle_sum) >> kOctetBitsU) |
                 (Word(high_sum) << kWordMinusOctetBits);
        high = Word(high_sum >> kOctetBitsU);
        return true;
    }
    bool step(unsigned bit) {
        Word low_half = (low >> 1U) | (middle << kWordLastBitU);
        Word middle_half = (middle >> 1U) | (high << kWordLastBitU);
        Word high_half = high >> 1U;
        U low_sum = (3 * U(low_half)) + (U(2) * bit);
        U middle_sum = (3 * U(middle_half)) + (low_sum >> kWordBitsU);
        U high_sum = (3 * U(high_half)) + (middle_sum >> kWordBitsU);
        low = Word(low_sum);
        middle = Word(middle_sum);
        high = Word(high_sum);
        return (high_sum >> kWordBitsU) == 0;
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
    static_assert(sizeof(AtlasEntry) == kAtlasEntryBytes);
    std::array<AtlasEntry, kByteValues> atlas;
    Word atlas_setup = 0, atlas_probes = 0, atlas_jumps = 0, scalar_steps = 0;
    Word right_prefixes = 0, inspections = 0, occupied_buckets = 0,
         scratch_bytes = 0, kneading_setup = 0;
    std::array<U, kSplitSlots> knead_num;
    std::array<bool, kSplitSlots> knead_flag;
    std::array<U, kSplitSlots> left_outlets, right_outlets;
    std::array<unsigned, kSplitSlots> left_rank, right_rank;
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
        U power = 1;
        U position = pow3(amount);
        for (int index = 0; index < kInverseIterations; ++index) {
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
            U scaled = 3 * knead_num[slot];
            U bound = U(1) << (slot + 1);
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

    struct Branch {
        U coefficient, cutoff;
        unsigned state;
        bool admitted;
    };
    struct VisitValue {
        U coefficient;
        U cutoff;
        unsigned state;
    };
    // Both split widths are at most 45 after removing the masked suffix.
    // Save deferred right branches, including their charge on a failed cut.
    template <bool Kneading, class F>
    void visit(unsigned stop, const std::array<U, kSplitSlots> &outlets,
               F &emit) {
        std::array<Branch, kMaxSplitBits> pending;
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
                emit(VisitValue{
                    current.coefficient,
                    outlets[current.state],
                    current.state,
                });
            } else {
                emit(current.coefficient, current.cutoff);
            }
            if (!resume_branch(pending, level, current)) {
                return;
            }
        }
    }
    bool resume_branch(std::array<Branch, kMaxSplitBits> &pending,
                       unsigned &level, Branch &current) {
        for (;;) {
            if (level == 0) {
                return false;
            }
            --level;
            // Zero marks a completed deferred branch.
            if (pending[level].state == 0) {
                continue;
            }
            charge();
            if (pending[level].admitted) {
                current = pending[level];
                pending[level].state = 0;
                ++level;
                return true;
            }
        }
    }
    template <class F>
    void walk_masked(unsigned stop, const std::array<U, kSplitSlots> &outlets,
                     F &emit) {
        if (use_kneading) {
            visit<true>(stop, outlets, emit);
        } else {
            auto rational = [&](U coefficient, U numerator) {
                emit(VisitValue{coefficient, numerator, 0U});
            };
            visit<false>(stop, outlets, rational);
        }
    }
    void build_atlas() {
        charge(kAtlasWork);
        atlas_setup = kAtlasWork;
        for (unsigned residue = 0; residue < kByteValues; ++residue) {
            unsigned cursor = residue;
            unsigned coefficient = 0;
            unsigned numerator = 1;
            for (unsigned index = 0; index < kOctetBits; ++index) {
                const unsigned bit = cursor & 1U;
                coefficient = (3 * coefficient) + (bit << index);
                cursor = ((3 * cursor) + bit) >> 1U;
                if (numerator != 0U) {
                    const unsigned den = 1U << (index + 1);
                    const unsigned scaled = 3 * numerator;
                    numerator = (bit != 0U) && scaled <= den
                                    ? 0
                                    : std::min(den, scaled - (bit * den));
                }
            }
            atlas[residue] = {coefficient, numerator};
        }
    }
    struct ExitInput {
        U inlet;
        U numerator;
    };
    unsigned exit_at(ExitInput input) {
        U numerator = input.numerator;
        A192 integer(input.inlet);
        unsigned denominator = left_bits;
        unsigned tick = left_bits + 1;
        // Keep short windows scalar. Selection is independent of the work cap.
        if ((atlas_setup == 0U) && scalar_steps >= kAtlasStepThreshold &&
            right_bits >= kOctetBits) {
            build_atlas();
        }
        while ((atlas_setup != 0U) &&
               denominator + kAtlasPrecisionHeadroom < kMaxFractionBits &&
               tick + kAtlasLastStep <= exit_limit) {
            charge();
            ++atlas_probes;
            const auto entry = atlas[integer.low & 255U];
            // The fractional coordinate is twice the physical fraction.
            U scaled_inlet = kPowerThreeEight * numerator;
            U debt = U(entry.correction) << (denominator + 1);
            // Localize the first exit from the unchanged inlet on rejection.
            if ((entry.cap == 0U) || scaled_inlet <= debt) {
                break;
            }
            U scaled = scaled_inlet - debt;
            U top = U(entry.cap) << denominator;
            if (scaled >= top) {
                numerator = entry.cap;
                denominator = kOctetBits;
            } else {
                numerator = scaled;
                denominator += kOctetBits;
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
            tick += kOctetBits;
        }
        return finish_scalar(integer, {numerator, denominator, tick});
    }
    struct ScalarState {
        U numerator;
        unsigned denominator;
        unsigned tick;
    };
    unsigned finish_scalar(A192 &integer, ScalarState state) {
        auto [numerator, denominator, tick] = state;
        while (tick <= exit_limit) {
            charge();
            ++scalar_steps;
            if (denominator >= kMaxFractionBits) {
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
    struct Parameters {
        unsigned width;
        unsigned height;
        unsigned stop;
        Word cap;
        bool masked;
    };
    explicit Solver(Parameters params)
        : bits(params.width), depth(params.height), exit_limit(params.stop),
          left_bits(params.masked ? (params.height - kSuffixBits) / 2
                                  : params.height / 2),
          right_bits(params.height - left_bits), max_work(params.cap),
          mask((U(1) << params.height) - 1), il(inv3(left_bits)),
          ir(inv3(params.height)), pk(pow3(left_bits)), pr(pow3(right_bits)),
          R(Word(1) << right_bits), Q(Word(1) << (params.width - left_bits)) {}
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
        if (ranks.size() > kByteValues) {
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
        return (key << kOctetBitsU) | Word(rank);
    }
    Word rank_for(U cutoff) const {
        auto it = std::lower_bound(ranks.begin(), ranks.end(), cutoff);
        if (it == ranks.end() || *it != cutoff) {
            throw std::logic_error("foreign left cutoff");
        }
        return Word(it - ranks.begin());
    }
    struct AcceptedCandidate {
        Word entry;
        Word rank;
        U residue;
        U coefficient;
        U u0;
    };
    void accept(AcceptedCandidate candidate) {
        const auto [entry, rank, residue, coefficient, u0] = candidate;
        ++raw;
        if ((entry & kByteMaskU) > rank) {
            return;
        }
        U seed = (residue - (U(entry >> kOctetBitsU) << left_bits)) & mask;
        if (seed == 0U) {
            return;
        }
        if (seed >= (U(1) << bits)) {
            throw std::logic_error("seed range mismatch");
        }
        ++positive;
        U next_inlet = ((pk * seed) + coefficient) >> left_bits;
        unsigned out = exit_at({next_inlet, u0});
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
        std::array<Word, kSplitSlots> sizes{};
        std::array<unsigned, kSplitSlots> resets{};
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
    struct MaskedAddContext {
        Word expected;
        unsigned prefix_bits;
        unsigned lowbits;
        Word slab;
        std::size_t capacity;
        const std::vector<U> &outlets;
        const std::vector<Word> &left_mask;
        std::vector<Word> &hit_mask;
        const std::vector<Word> &suffix_masks;
        const std::array<U, kWordBits> &suffix;
    };
    void add_masked_prefix(const MaskedAddContext &context, VisitValue value) {
        const auto &[expected, prefix_bits, lowbits, slab, capacity, outlets,
                     left_mask, hit_mask, suffix_masks, suffix] = context;
        const auto [coefficient, u0, state] = value;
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
        U c0 = kPowerThreeSix * coefficient;
        Word base = Word(ir * c0) & (R - 1);
        Word bucket = (base >> lowbits) & slab;
        Word top = base >> prefix_bits;
        Word live =
            left_mask[bucket] & std::rotl(suffix_masks[outlet_index], int(top));
        hit_mask[bucket] |= live;
        while (live != 0) {
            charge();
            unsigned target = unsigned(std::countr_zero(live));
            live &= live - 1;
            unsigned delta = (target - top) & kWordLastBitU;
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
    }
    struct MaskedConsumeContext {
        unsigned lowbits;
        unsigned slab_bits;
        Word slab;
        const std::vector<Word> &hit_mask;
        const std::vector<std::uint32_t> &prefix;
        const std::vector<std::uint32_t> &head;
        const std::vector<std::uint32_t> &next;
        std::uint32_t none;
    };
    void consume_masked(const MaskedConsumeContext &context, VisitValue value) {
        const auto &[lowbits, slab_bits, slab, hit_mask, prefix, head, next,
                     none] = context;
        const auto [coefficient, u0, state] = value;
        auto address = [&](Word position) {
            Word bucket_index = position & slab;
            unsigned top = unsigned(position >> slab_bits);
            Word lower = top ? ((Word(1) << top) - 1) : 0;
            return prefix[bucket_index] +
                   unsigned(std::popcount(hit_mask[bucket_index] & lower));
        };
        ++left;
        Word rank = use_kneading ? left_rank[state] : rank_for(u0);
        U residue = (-il * coefficient) & mask;
        Word upper_key = Word(residue >> left_bits);
        Word lower_key = (upper_key - Q + 1) & (R - 1);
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
                    Word scaled = table[index];
                    Word key = scaled >> kOctetBitsU;
                    if (key < lo || key > hi) {
                        continue;
                    }
                    accept({scaled, rank, residue, coefficient, u0});
                }
            }
        };
        if (lower_key <= upper_key) {
            range(lower_key, upper_key);
        } else {
            range(lower_key, R - 1);
            range(0, upper_key);
        }
    }
    void run_masked(Word expected) {
        const unsigned prefix_bits = right_bits - 6;
        const unsigned lowbits = bits - left_bits;
        const unsigned slab_bits = depth - bits - 6;
        const Word slab = (Word(1) << slab_bits) - 1;
        const Word pmask = (Word(1) << (depth - bits)) - 1;
        const std::size_t slabs = std::size_t(1) << slab_bits;
        if ((expected == 0U) || expected > max_work || slabs > max_work) {
            throw Limit("masked range workspace exceeds budget");
        }
        if (count_words(prefix_bits) != expected) {
            throw std::invalid_argument("incorrect right prefix count");
        }
        prepare_ranks();
        charge((3 * slabs) + 1);
        std::vector<Word> left_mask(slabs, 0);
        std::vector<Word> hit_mask(slabs, 0);
        std::vector<std::uint32_t> prefix(slabs + 1, 0);
        auto mark = [&](VisitValue value) {
            const U coefficient = value.coefficient;
            charge(2);
            U residue = (-il * coefficient) & mask;
            Word position = Word(residue >> bits);
            left_mask[position & slab] |= Word(1) << (position >> slab_bits);
            position = (position - 1) & pmask;
            left_mask[position & slab] |= Word(1) << (position >> slab_bits);
        };
        charge(2ULL * (prefix_bits + 1));
        auto outlets = greedy_ladder(prefix_bits);
        use_kneading = expected >= kKneadingThreshold;
        if (use_kneading) {
            setup_kneading(prefix_bits, outlets);
        }
        walk_masked(left_bits, left_outlets, mark);
        std::vector<Word> suffix_masks(outlets.size(), 0);
        std::array<U, 64> suffix{};
        Word seen = 0;
        unsigned suffix_count = 0;
        auto six = [&](U coefficient, U) {
            Word delta = Word(ir * coefficient) & kWordLastBitU;
            if (seen & (Word(1) << delta)) {
                throw std::logic_error("duplicate suffix");
            }
            seen |= Word(1) << delta;
            suffix[delta] = coefficient;
            ++suffix_count;
            for (std::size_t index = 0; index < outlets.size(); ++index) {
                charge();
                if ((coefficient << (prefix_bits + 1)) <
                    kPowerThreeSix * outlets[index]) {
                    suffix_masks[index] |= Word(1) << delta;
                }
            }
        };
        visit<false>(kSuffixBits, left_outlets, six);
        const std::size_t capacity = expected > max_work / suffix_count
                                         ? max_work
                                         : expected * suffix_count;
        charge();
        table.reserve(capacity);
        const MaskedAddContext add_context{
            expected, prefix_bits, lowbits,  slab,         capacity,
            outlets,  left_mask,   hit_mask, suffix_masks, suffix,
        };
        auto add_prefix = [&](VisitValue value) {
            add_masked_prefix(add_context, value);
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
        std::vector<std::uint32_t> head(occupied_buckets, none);
        std::vector<std::uint32_t> next(table.size(), none);
        auto address = [&](Word position) {
            Word bucket_index = position & slab;
            unsigned top = unsigned(position >> slab_bits);
            Word lower = top ? ((Word(1) << top) - 1) : 0;
            return prefix[bucket_index] +
                   unsigned(std::popcount(hit_mask[bucket_index] & lower));
        };
        for (std::size_t index = 0; index < table.size(); ++index) {
            charge();
            Word position = (table[index] >> kOctetBitsU) >> lowbits;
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
        const MaskedConsumeContext consume_context{
            lowbits, slab_bits, slab, hit_mask, prefix, head, next, none,
        };
        auto consume = [&](VisitValue value) {
            consume_masked(consume_context, value);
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
            for (unsigned index = 0; index < kByteValues; ++index) {
                charge();
                while (cursor < right &&
                       (table[cursor] >> (shift + kOctetBits)) < index) {
                    ++cursor;
                }
                start[index] = cursor;
            }
            start[kByteValues] = unsigned(right);
        }
        auto bound = [&](Word key) {
            if (key == R) {
                return table.end();
            }
            auto begin = table.begin();
            auto end = table.end();
            if (bucket) {
                unsigned index = unsigned(key >> shift);
                begin += start[index];
                end = table.begin() + start[index + 1];
            }
            return std::lower_bound(begin, end, key << kOctetBitsU);
        };
        auto consume = [&](U coefficient, U u0) {
            ++left;
            Word rank = rank_for(u0);
            U residue = (-il * coefficient) & mask;
            Word upper_key = Word(residue >> left_bits);
            Word lower_key = (upper_key - Q + 1) & (R - 1);
            auto range = [&](Word lo, Word hi) {
                charge();
                auto cursor = bound(lo);
                auto finish = bound(hi + 1);
                for (; cursor != finish; ++cursor) {
                    charge();
                    accept({*cursor, rank, residue, coefficient, u0});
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
static bool parse_mahler_arguments(
    PyObject *args, unsigned long (&bounds)[mahler_range_detail::kBoundsCount],
    bool &masked) {
    if (PyTuple_GET_SIZE(args) != mahler_range_detail::kBoundsCount &&
        PyTuple_GET_SIZE(args) != mahler_range_detail::kMaskedArgCount) {
        PyErr_SetString(PyExc_TypeError,
                        "expected five bounds and optional mask width");
        return false;
    }
    for (int index = 0; index < mahler_range_detail::kBoundsCount; ++index) {
        PyObject *item = PyTuple_GET_ITEM(args, index);
        if (!PyLong_CheckExact(item)) {
            PyErr_SetString(PyExc_TypeError, "expected exact integer bounds");
            return false;
        }
        bounds[index] = PyLong_AsUnsignedLong(item);
        if (PyErr_Occurred() != nullptr) {
            return false;
        }
        if (bounds[index] > mahler_range_detail::kMaxPublicBound) {
            PyErr_SetString(PyExc_ValueError, "Mahler bound out of range");
            return false;
        }
    }
    masked = PyTuple_GET_SIZE(args) == mahler_range_detail::kMaskedArgCount;
    if (masked) {
        PyObject *item = PyTuple_GET_ITEM(args, 5);
        if (!PyLong_CheckExact(item) ||
            PyLong_AsLong(item) != mahler_range_detail::kSuffixBits ||
            (PyErr_Occurred() != nullptr)) {
            if (PyErr_Occurred() == nullptr) {
                PyErr_SetString(PyExc_ValueError, "mask width must be six");
            }
            return false;
        }
    }
    return true;
}
static PyObject *mahler_range(PyObject * /*unused*/, PyObject *args) {
    unsigned long bounds[mahler_range_detail::kBoundsCount];
    bool masked;
    if (!parse_mahler_arguments(args, bounds, masked)) {
        return nullptr;
    }
    const unsigned bits = unsigned(bounds[0]);
    const unsigned depth = unsigned(bounds[1]);
    const unsigned exit_limit = unsigned(bounds[2]);
    const unsigned long long max_work = bounds[3];
    const unsigned long long right_count = bounds[4];
    const unsigned split = masked && depth >= 6 ? (depth - 6) / 2 : depth / 2;
    if (depth < 2 || depth > mahler_range_detail::kMaxDepth || bits < split ||
        bits > depth || bits > mahler_range_detail::kMaxInputBits ||
        exit_limit > mahler_range_detail::kMaxExitLimit || (max_work == 0U) ||
        exit_limit < depth || right_count > max_work ||
        depth - split >= mahler_range_detail::kWordBits ||
        right_count > (1ULL << (depth - split)) ||
        (masked && (depth < mahler_range_detail::kMinimumMaskedDepth ||
                    depth < bits + mahler_range_detail::kSuffixBits ||
                    depth - bits - mahler_range_detail::kSuffixBits >
                        mahler_range_detail::kMaxSlabBits ||
                    depth - split < mahler_range_detail::kSuffixBits))) {
        PyErr_SetString(PyExc_ValueError, "invalid Mahler range bounds");
        return nullptr;
    }
    try {
        mahler_range_detail::Solver solver(
            {bits, depth, exit_limit, max_work, masked});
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
