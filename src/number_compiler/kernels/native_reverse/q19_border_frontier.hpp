#ifndef NUMBER_COMPILER_NATIVE_Q19_BORDER_FRONTIER_HPP
#define NUMBER_COMPILER_NATIVE_Q19_BORDER_FRONTIER_HPP

#include "../native_common/bitplane_word.hpp"
#include "../native_common/hash_mix.hpp"
#include "pair_half_kick.hpp"

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <type_traits>
#include <unordered_map>
#include <utility>
#include <vector>

namespace causal_add::border {
using Word = bitplane_word::Word;
using Planes = std::array<Word, 5>;
using Id = std::uint32_t;
using bitplane_word::ones;
using bitplane_word::reverse_bits;

// One of K0, K1, or identity. Composition is in spatial order.
constexpr unsigned pass = 2;
constexpr unsigned apply(unsigned f, unsigned x) { return f == pass ? x : f; }
constexpr unsigned then(unsigned a, unsigned b) { return b == pass ? a : b; }
struct Bilateral {
    unsigned forward = pass, backward = pass;
};
constexpr Bilateral join(Bilateral a, Bilateral b) {
    return {then(a.forward, b.forward), then(b.backward, a.backward)};
}
inline Word reversed(Word w, unsigned n) {
    return reverse_bits(w & ones(n)) >> (64U - n);
}
inline unsigned digit(const Planes &p, unsigned at) {
    unsigned v = 0;
    for (unsigned k = 0; k < 5; ++k)
        v |= unsigned((p[k] >> at) & 1U) << k;
    return v;
}
inline void put(Planes &p, unsigned at, unsigned v) {
    for (unsigned k = 0; k < 5; ++k)
        p[k] |= Word((v >> k) & 1U) << at;
}
inline Word greater(const Planes &p) { return p[4] | (p[3] & (p[1] | p[2])); }
inline Word equal(const Planes &p) {
    return p[0] & ~p[1] & ~p[2] & p[3] & ~p[4];
}
inline Bilateral bilateral(const Planes &p, unsigned n) {
    const Word reset = ~equal(p) & ones(n), g = greater(p);
    if (!reset)
        return {};
    return {unsigned((g >> (63 - std::countl_zero(reset))) & 1U),
            unsigned((g >> std::countr_zero(reset)) & 1U)};
}
// Birth erases the reset sheet, but only after actual directed outgoing
// carries are selected.  The two skew EQ letters must remain distinct.
struct BirthMarker {
    int a, b;
};
constexpr BirthMarker birth_marker(unsigned s, unsigned f, unsigned b) {
    const int x = int(s) - 9 * int(f);
    const int delta = int(b) - int(f);
    return {x + delta, x - 10 * delta};
}
// 9 is EQ, not the reset representative of zero.  Raw 18 represents
// marker 9.  For a reset-only constant marker the next interior is 2*x.
constexpr int reset_marker(unsigned s) {
    return s == 9U ? -1 : int(s > 9U ? s - 9U : s);
}
inline Word coefficient_matches(const Planes &p, unsigned s) {
    Word match = ~Word{0};
    for (unsigned k = 0; k < 5; ++k)
        match &= (s & (1U << k)) ? p[k] : ~p[k];
    return match;
}
inline Word reset_marker_matches(const Planes &p, unsigned x) {
    if (x == 0U)
        return coefficient_matches(p, 0);
    if (x == 9U)
        return coefficient_matches(p, 18);
    return coefficient_matches(p, x) | coefficient_matches(p, x + 9U);
}
// Complete correlated marker face for an already conditioned word. The
// fifth bit sign-extends -1; adjacent sums are exact in [0,18].
struct BirthFace {
    Planes a{}, b{};
};
inline BirthFace birth_face(const std::array<Word, 4> &base, Word g, Word e,
                            Word f, Word b, Word mask) {
    BirthFace out;
    Word carry = g;
    for (unsigned k = 0; k < 4; ++k) {
        const Word x = (base[k] ^ carry) & ~e & mask;
        out.a[k] = out.b[k] = x;
        carry &= base[k];
    }
    const Word skew_a = e & f & ~b, skew_b = e & b & ~f;
    out.a[0] |= e & ~b;
    out.b[0] |= e & ~f;
    out.a[1] |= e & (f ^ b);
    out.b[1] |= e & (f ^ b);
    out.a[2] |= skew_a;
    out.b[2] |= skew_b;
    out.a[3] |= e & ~(f & b);
    out.b[3] |= e & ~(f & b);
    out.a[4] = skew_a;
    out.b[4] = skew_b;
    return out;
}
inline Planes birth_output(const BirthFace &face, unsigned n, unsigned first) {
    Planes output{};
    Word carry = 0;
    const Word mask = ones(n);
    for (unsigned k = 0; k < 5; ++k) {
        const Word a = face.a[k], b = face.b[k] << 1U, x = a ^ b;
        output[k] = ((x ^ carry) & mask & ~Word{1}) | Word((first >> k) & 1U);
        carry = (a & b) | (x & carry);
    }
    return output;
}
// Complete directed carry and digit response at an admitted leaf. No prefix
// doubling; native binary addition supplies every carry-in bit.
struct Mark {
    std::array<Word, 4> low{}, high{};
    Word incoming_low = 0, incoming_high = 0;
    Word outgoing_low = 0, outgoing_high = 0;
};
struct LeafResponse {
    Planes output{};
    Mark mark{};
};
template <bool Marked = true>
inline std::conditional_t<Marked, LeafResponse, Planes>
leaf(const Planes &p, unsigned n, unsigned a, unsigned b, bool growth,
     unsigned prior) {
    const Word mask = ones(n), g = greater(p) & mask, e = equal(p) & mask;
    Word cin = (((g | e) + g + a) ^ e) & mask;
    const Word rg = reversed(g, n), re = reversed(e, n);
    Word back = reversed(((rg | re) + rg + b) ^ re, n);
    std::conditional_t<Marked, LeafResponse, Planes> response{};
    auto &output = [&]() -> Planes & {
        if constexpr (Marked)
            return response.output;
        else
            return response;
    }();
    if constexpr (Marked) {
        response.mark.incoming_low = cin;
        response.mark.incoming_high = back;
        response.mark.outgoing_low = g | (e & cin);
        response.mark.outgoing_high = g | (e & back);
    }
    const std::array<Word, 4> base{p[0], p[1] ^ g, p[2] ^ (~p[1] & g),
                                   p[3] ^ g ^ (~p[2] & ~p[1] & g)};
    const Word keep = ~(e & cin) & mask, keep_back = ~(e & back) & mask;
    // Marked recursive source actions use the normalized birth face, not
    // an intermediate decimal row. Keep exact digit/carry marks separately.
    // Unmarked SIMD leaves retain the equivalent lower-cost direct sum.
    if constexpr (Marked) {
        if (growth) {
            const auto face = birth_face(base, g, e, response.mark.outgoing_low,
                                         response.mark.outgoing_high, mask);
            output = birth_output(
                face, n,
                unsigned(phase::digit(int(digit(p, 0)), int(a))) + prior);
        }
    }
    Word sumcarry = 0;
    for (unsigned k = 0; k < 4; ++k) {
        const Word low = (base[k] ^ cin) & keep;
        const Word high = (base[k] ^ back) & keep_back;
        if constexpr (Marked) {
            response.mark.low[k] = low;
            response.mark.high[k] = high;
        }
        cin &= base[k];
        back &= base[k];
        if constexpr (Marked) {
            if (growth)
                continue;
        }
        const Word reflected =
            growth ? ((high << 1U) | ((prior >> k) & 1U)) & mask : high;
        const Word x = low ^ reflected;
        output[k] = x ^ sumcarry;
        sumcarry = (low & reflected) | (x & sumcarry);
    }
    if constexpr (Marked) {
        if (!growth)
            output[4] = sumcarry;
    } else
        output[4] = sumcarry;
    return response;
}
// A protected uniform interior is a closed local marked action. The
// nearest actual non-nine resets on both sides supply the two carry bits.
// No equality-nine run is admitted by this guard. The successor is even,
// hence remains a reset state. Growth only shifts the identical high digit.
struct UniformMark {
    unsigned carry, emitted, successor;
};
constexpr UniformMark uniform_mark(unsigned s) {
    const unsigned c = unsigned(s >= 10U), d = (s + c) % 10U;
    return {c, d, 2U * d};
}
constexpr auto uniform_four = [] {
    std::array<unsigned, 19> out{};
    for (unsigned s = 0; s < 19; ++s) {
        if (s == 9U) {
            out[s] = 255;
            continue;
        }
        const auto a = uniform_mark(s).successor;
        const auto b = uniform_mark(a).successor;
        const auto c = uniform_mark(b).successor;
        out[s] = uniform_mark(c).successor;
    }
    return out;
}();
// Strong default admission: a uniform source, or a period within a native
// word whose cyclic interior has the same uniform successor for both growth
// alternatives. Check the entire acquired source, not an observed future.
// Arbitrary repeated grammars can still be exercised by the explicit audit
// mode; a repeat alone is not a safe performance prediction.
template <typename Read> unsigned uniformizing(Read read, std::size_t n) {
    if (n < 128)
        return 0;
    unsigned period = 0;
    for (unsigned p = 1; p <= 64; ++p) {
        bool matches = true;
        for (unsigned i = p; i < 128; ++i)
            if (read(i) != read(i % p)) {
                matches = false;
                break;
            }
        if (matches) {
            period = p;
            break;
        }
    }
    if (!period)
        return 0;
    if (period != 1) {
        std::array<unsigned, 64> lo{}, hi{};
        unsigned reset = 0;
        while (reset < period && read(reset) == 9)
            ++reset;
        if (reset == period)
            return 0;
        unsigned c = unsigned(read(reset) > 9);
        for (unsigned i = 1; i <= period; ++i) {
            const unsigned j = (reset + i) % period, s = read(j);
            lo[j] = unsigned(phase::digit(int(s), int(c)));
            c = unsigned(phase::carry(int(s), int(c)));
        }
        c = unsigned(read(reset) > 9);
        for (unsigned i = 1; i <= period; ++i) {
            const unsigned j = (reset + period - (i % period)) % period,
                           s = read(j);
            hi[j] = unsigned(phase::digit(int(s), int(c)));
            c = unsigned(phase::carry(int(s), int(c)));
        }
        const unsigned target = lo[0] + hi[0];
        if (target % 2U)
            return 0;
        for (unsigned i = 0; i < period; ++i)
            if (lo[i] + hi[i] != target ||
                lo[i] + hi[(i + period - 1) % period] != target)
                return 0;
    }
    for (std::size_t i = 128; i < n; ++i)
        if (read(i) != read(i % period))
            return 0;
    return period;
}
struct Work {
    std::uint64_t hits = 0, joins = 0, leaves = 0, skipped_columns = 0,
                  nodes = 0, peak_bytes = 0, steps = 0, births = 0,
                  admission_columns = 0, reclaims = 0, retained_actions = 0,
                  marker_runs = 0;
};
struct Refused {};
struct Node {
    Id left = 0, right = 0;
    std::size_t size = 0;
    unsigned first = 0, last = 0;
    Bilateral ports;
    Planes planes{};
    int uniform = -1;
    int marker = -1; // all raw columns reset to the same birth marker
};
// Source authority is the exact canonical folded pair grammar. A complete
// current pair field is the source of the next step, not an occurrence key.
// Memo entries include the ordered receiving ports; growth and prior high
// digit are *local input symbols*, not a stored sequence of future births.
// Receiving symbols are a finite alphabet, not a general dictionary.
constexpr unsigned receiving_slot(unsigned a, unsigned b, bool growth,
                                  unsigned prior) {
    return growth ? 4U + 10U * (2U * a + b) + prior : 2U * a + b;
}
struct ResponseRow {
    Word occupied = 0;
    std::vector<Id> values;
    Id get(unsigned slot) const {
        const Word bit = Word{1} << slot;
        return (occupied & bit) ? values[static_cast<std::size_t>(
                                      std::popcount(occupied & (bit - 1)))]
                                : 0;
    }
    void set(unsigned slot, Id id) {
        const Word bit = Word{1} << slot;
        const auto rank = std::popcount(occupied & (bit - 1));
        if (occupied & bit) {
            values[static_cast<std::size_t>(rank)] = id;
            return;
        }
        values.insert(values.begin() + rank, id);
        occupied |= bit;
    }
};
struct PairHash {
    template <typename A, typename B>
    std::size_t operator()(const std::pair<A, B> &key) const noexcept {
        using number_compiler::native::mix64;
        return std::size_t(
            mix64(mix64(std::uint64_t(key.first)) ^ std::uint64_t(key.second)));
    }
};
struct LeafHash {
    std::size_t
    operator()(const std::pair<unsigned, Planes> &key) const noexcept {
        using number_compiler::native::mix64;
        auto h = mix64(key.first);
        for (auto plane : key.second)
            h = mix64(h ^ plane);
        return std::size_t(h);
    }
};
struct Action {
    Id output = 0, left = 0, right = 0;
    Id source = 0;
    unsigned slot = 0;
    Mark mark{}; // leaf joint carry/digit support; joins retain child actions
    // A uniform transfer has an analytic marked response: all interior
    // ingresses are the reset bit (or the two actual EQ inlets), with only
    // the first/last ingress exceptions. Store its source and receiving ports.
    int uniform = -1;
    unsigned inlet_low = 0, inlet_high = 0, prior_high = 0;
    bool growth = false;
    // Endpoint-only birth contraction. The source ID and exact inlet pair
    // retain immediate-mark authority; they are NOT a uniform digit mark.
    bool marker_run = false;
};
class Bank {
    using LeafKey = std::pair<unsigned, Planes>;
    std::vector<Node> nodes{Node{}};
    std::vector<Action> actions{Action{}};
    std::vector<ResponseRow> responses{ResponseRow{}};
    std::unordered_map<LeafKey, Id, LeafHash> leaf_ids;
    std::unordered_map<std::pair<Id, Id>, Id, PairHash> join_ids;
    std::unordered_map<std::pair<std::size_t, unsigned>, Id, PairHash>
        constant_ids;
    std::uint64_t cap, held = 0;
    Work &work;
    void charge(std::uint64_t n) {
        if (n > cap - held)
            throw Refused{};
        held += n;
        work.peak_bytes = std::max(work.peak_bytes, held);
    }
    Id intern_leaf(unsigned n, const Planes &p) {
        const LeafKey key{n, p};
        if (const auto it = leaf_ids.find(key); it != leaf_ids.end())
            return it->second;
        charge(512); // node/response-row capacity, hash key/bucket and
                     // allocator margin
        const Id id = Id(nodes.size());
        const unsigned first = digit(p, 0);
        const Word mask = ones(n);
        bool uniform = true;
        for (unsigned k = 0; k < 5; ++k)
            uniform &= p[k] == (((first >> k) & 1U) ? mask : 0U);
        const int x = reset_marker(first);
        const bool marker_uniform =
            x >= 0 &&
            (uniform || (reset_marker_matches(p, unsigned(x)) & mask) == mask);
        nodes.push_back({0, 0, n, first, digit(p, n - 1), bilateral(p, n), p,
                         uniform ? int(first) : -1, marker_uniform ? x : -1});
        responses.emplace_back();
        leaf_ids.emplace(key, id);
        ++work.nodes;
        return id;
    }
    Id intern_join(Id a, Id b) {
        const Node l = nodes[a], r = nodes[b];
        // Equal uniform children are one exact run action, not a binary tree
        // of identical physical copies. Width is geometric output extent.
        if (l.uniform >= 0 && l.uniform == r.uniform)
            return constant(l.size + r.size, unsigned(l.uniform));
        const auto key = std::pair{a, b};
        if (const auto it = join_ids.find(key); it != join_ids.end())
            return it->second;
        charge(512);
        const Id id = Id(nodes.size());
        nodes.push_back({a,
                         b,
                         l.size + r.size,
                         l.first,
                         r.last,
                         join(l.ports, r.ports),
                         {},
                         l.uniform == r.uniform ? l.uniform : -1,
                         l.marker == r.marker ? l.marker : -1});
        responses.emplace_back();
        join_ids.emplace(key, id);
        ++work.nodes;
        return id;
    }
    template <typename Read>
    Id build(Read read, std::size_t start, std::size_t n) {
        if (n <= 64) {
            Planes p{};
            for (unsigned i = 0; i < n; ++i)
                put(p, i, read(start + i));
            work.admission_columns += n;
            return intern_leaf(unsigned(n), p);
        }
        const std::size_t blocks = (n - 1) / 64;
        const std::size_t split = 64 * std::bit_floor(blocks);
        const Id left = build(read, start, split);
        const Id right = build(read, start + split, n - split);
        return intern_join(left, right);
    }
    Id constant(std::size_t n, unsigned d) {
        if (n <= 64) {
            Planes p{};
            for (unsigned k = 0; k < 5; ++k)
                if ((d >> k) & 1U)
                    p[k] = ones(unsigned(n));
            return intern_leaf(unsigned(n), p);
        }
        const auto key = std::pair{n, d};
        if (const auto it = constant_ids.find(key); it != constant_ids.end())
            return it->second;
        charge(512);
        const Id id = Id(nodes.size());
        const unsigned port = d == 9 ? pass : unsigned(d > 9);
        nodes.push_back(
            {0, 0, n, d, d, {port, port}, {}, int(d), reset_marker(d)});
        responses.emplace_back();
        constant_ids.emplace(key, id);
        ++work.nodes;
        return id;
    }
    Id with_ends(std::size_t n, unsigned d, unsigned first, unsigned last) {
        if (first == d && last == d)
            return constant(n, d);
        if (n <= 64) {
            Planes p = nodes[constant(n, d)].planes;
            for (unsigned k = 0; k < 5; ++k) {
                p[k] = (p[k] & ~Word(1)) | Word((first >> k) & 1U);
                const Word tail = Word(1) << (n - 1);
                p[k] = (p[k] & ~tail) | (((last >> k) & 1U) ? tail : 0U);
            }
            return intern_leaf(unsigned(n), p);
        }
        const auto split = 64 * std::bit_floor((n - 1) / 64);
        // A one-digit right fringe has a single endpoint, not two.
        const Id a = with_ends(split, d, first, d);
        const Id b = n - split == 1 ? constant(1, last)
                                    : with_ends(n - split, d, d, last);
        return intern_join(a, b);
    }
    Id transform(Id id, unsigned a, unsigned b, bool growth, unsigned prior) {
        const auto slot = receiving_slot(a, b, growth, prior);
        if (const Id hit = responses[id].get(slot)) {
            ++work.hits;
            work.skipped_columns += nodes[id].size;
            return hit;
        }
        const Node source = nodes[id]; // recursive interning may reallocate
        Action result;
        if (growth && source.marker >= 0 && source.uniform < 0) {
            // The guarded reset-marker word is constant even when its raw
            // high/low sheets vary. The internal action has no source-sheet
            // dependency. Only the first physical seam needs the actual
            // incoming digit. Preserve the raw mark authority by reference.
            const unsigned d = unsigned(2 * source.marker);
            const unsigned first =
                unsigned(phase::digit(int(source.first), int(a))) + prior;
            result.output = with_ends(source.size, d, first, d);
            result.marker_run = true;
            result.inlet_low = a;
            result.inlet_high = b;
            result.growth = true;
            result.prior_high = prior;
            ++work.joins;
            ++work.marker_runs;
            work.skipped_columns += source.size;
        } else if (source.size > 64 && source.uniform >= 0) {
            const int s = source.uniform;
            const unsigned al = s == 9 ? a : unsigned(s > 9);
            const unsigned br = s == 9 ? b : unsigned(s > 9);
            const unsigned low = unsigned(phase::digit(s, int(al)));
            const unsigned high = unsigned(phase::digit(s, int(br)));
            const unsigned first =
                unsigned(phase::digit(s, int(a))) + (growth ? prior : high);
            const unsigned last =
                low + (growth ? high : unsigned(phase::digit(s, int(b))));
            result.output = with_ends(source.size, low + high, first, last);
            result.uniform = s;
            result.inlet_low = a;
            result.inlet_high = b;
            result.growth = growth;
            result.prior_high = growth ? prior : 0;
            ++work.joins;
            work.skipped_columns += source.size;
        } else if (!source.left) {
            const auto response =
                leaf(source.planes, unsigned(source.size), a, b, growth, prior);
            result.output = intern_leaf(unsigned(source.size), response.output);
            result.mark = response.mark;
            ++work.leaves;
        } else {
            const Node l = nodes[source.left], r = nodes[source.right];
            const unsigned a_mid = apply(l.ports.forward, a);
            const unsigned b_mid = apply(r.ports.backward, b);
            const unsigned high =
                unsigned(phase::digit(int(l.last), int(b_mid)));
            result.left = transform(source.left, a, b_mid, growth, prior);
            result.right = transform(source.right, a_mid, b, growth, high);
            result.output = intern_join(actions[result.left].output,
                                        actions[result.right].output);
            ++work.joins;
        }
        // Child interning can reallocate either bank; reacquire the row by ID.
        charge(640);
        const Id action = Id(actions.size());
        result.source = id;
        result.slot = slot;
        actions.push_back(result);
        responses[id].set(slot, action);
        return action;
    }
    Id append(Id id, unsigned d) {
        const Node n = nodes[id];
        if (n.uniform >= 0 && unsigned(n.uniform) == d)
            return constant(n.size + 1, d);
        if (n.size <= 64) {
            if (n.size < 64) {
                Planes p = n.planes;
                put(p, unsigned(n.size), d);
                return intern_leaf(unsigned(n.size + 1), p);
            }
        } else {
            // Canonical split: the left child is the largest complete
            // power-of-two block prefix strictly smaller than the word.
            const auto l = n.left ? nodes[n.left].size
                                  : 64 * std::bit_floor((n.size - 1) / 64);
            const auto r = n.size - l;
            if (l != r) {
                const auto left =
                    n.left ? n.left : constant(l, unsigned(n.uniform));
                const auto right =
                    n.right ? n.right : constant(r, unsigned(n.uniform));
                return intern_join(left, append(right, d));
            }
        }
        Planes p{};
        put(p, 0, d);
        return intern_join(id, intern_leaf(1, p));
    }
    template <typename Emit> void flatten(Id id, Emit &emit) const {
        const Node &n = nodes[id];
        if (n.uniform >= 0) {
            // Only the requested final physical publication expands a run.
            for (std::size_t i = 0; i < n.size; ++i)
                emit(unsigned(n.uniform));
        } else if (n.left) {
            flatten(n.left, emit);
            flatten(n.right, emit);
        } else
            for (unsigned i = 0; i < n.size; ++i)
                emit(digit(n.planes, i));
    }

  public:
    Id root = 0;
    int center;
    Bank(std::uint64_t bytes, Work &w, int middle)
        : cap(bytes), work(w), center(middle) {
        charge(1024);
    }
    template <typename Read>
    bool admit(Read read, std::size_t size, bool require_sharing = true) {
        if (!size)
            return false;
        root = build(read, 0, size);
        // The literal source is acquired once. Do not open an action for
        // each occurrence to decide whether the grammar has repeated leaves.
        return !require_sharing || leaf_ids.size() < (size + 63) / 64;
    }
    // The caller has compared every acquired symbol with this period.
    // Compile the proven repeat by phase and subtree length rather than
    // re-reading its physical copies. Constant words use the same DAG bank.
    template <typename Read>
    void admit_period(Read read, std::size_t size, unsigned period) {
        if (period == 1) {
            root = constant(size, read(0));
            return;
        }
        std::unordered_map<std::pair<std::size_t, unsigned>, Id, PairHash> memo;
        auto build_repeat = [&](auto &self, std::size_t n,
                                unsigned offset) -> Id {
            const auto key = std::pair{n, offset};
            if (const auto it = memo.find(key); it != memo.end())
                return it->second;
            Id id;
            if (n <= 64) {
                Planes p{};
                for (unsigned i = 0; i < n; ++i)
                    put(p, i, read((offset + i) % period));
                id = intern_leaf(unsigned(n), p);
            } else {
                const auto split = 64 * std::bit_floor((n - 1) / 64);
                const Id l = self(self, split, offset);
                const Id r =
                    self(self, n - split, unsigned((offset + split) % period));
                id = intern_join(l, r);
            }
            charge(128);
            memo.emplace(key, id);
            return id;
        };
        root = build_repeat(build_repeat, size, 0);
    }
    void step() {
        const Node n = nodes[root];
        const unsigned middle_in = apply(n.ports.forward, 0);
        const unsigned total =
            center < 0 ? middle_in : unsigned(2 * center) + middle_in;
        const unsigned b = center < 0 ? middle_in : total / 10;
        const unsigned middle_digit = total % 10;
        const bool birth = apply(n.ports.backward, b) != 0;
        const auto last_marker = birth_marker(
            n.last, middle_in, unsigned(phase::carry(int(n.last), int(b))));
        Id next = actions[transform(root, 0, b, birth, birth ? 1U : 0U)].output;
        int next_center = center < 0 ? -1 : int(middle_digit);
        if (birth) {
            if (center < 0)
                next_center = last_marker.b;
            else {
                const int sum =
                    last_marker.b + 2 * center - 9 * int(center >= 5);
                next = append(next, unsigned(sum));
                next_center = -1;
            }
        }
        // Publish atomically; budget refusal before here leaves the source
        // and center untouched. Retained actions contain no occurrence clock.
        root = next;
        center = next_center;
        ++work.steps;
        work.births += unsigned(birth);
    }
    // Reclaim from the last *committed* source DAG. A failed transform may
    // have interned partial results, but it has not changed root or center.
    // Relocate live source nodes and compatible marked action chains,
    // then rebuild exact interners. No physical digit walk.
    void reclaim(bool keep_responses = true) {
        decltype(responses){}.swap(responses);
        decltype(leaf_ids){}.swap(leaf_ids);
        decltype(join_ids){}.swap(join_ids);
        decltype(constant_ids){}.swap(constant_ids);
        const std::uint64_t scratch =
            1024U + nodes.capacity() * sizeof(Node) + nodes.size() * sizeof(Id);
        if (scratch > cap)
            throw Refused{};
        std::vector<Id> relocation(nodes.size(), 0);
        constexpr Id marked = ~Id(0);
        std::size_t live = 0;
        auto visit = [&](auto &self, Id id) -> void {
            if (relocation[id])
                return;
            relocation[id] = marked;
            ++live;
            const Node &n = nodes[id];
            if (n.left) {
                self(self, n.left);
                self(self, n.right);
            }
        };
        visit(visit, root);
        const std::uint64_t compact_peak = scratch + (live + 1) * sizeof(Node);
        const std::uint64_t retained = 1024U + 512U * live;
        const auto old_action_bytes = actions.capacity() * sizeof(Action);
        const auto remap_bytes = actions.size() * sizeof(Id);
        if (!keep_responses || compact_peak > cap || retained > cap ||
            old_action_bytes + remap_bytes >
                cap - std::max(compact_peak, retained)) {
            decltype(actions){Action{}}.swap(actions);
            keep_responses = false;
        }
        if (compact_peak > cap || retained > cap)
            throw Refused{};
        work.peak_bytes =
            std::max(work.peak_bytes,
                     compact_peak +
                         (keep_responses ? old_action_bytes + remap_bytes : 0));
        std::vector<Node> next;
        next.reserve(live + 1);
        next.push_back(Node{});
        // Children precede parents in the original interner.
        for (Id id = 1; id < nodes.size(); ++id) {
            if (relocation[id] != marked)
                continue;
            Node n = nodes[id];
            if (n.left) {
                n.left = relocation[n.left];
                n.right = relocation[n.right];
            }
            relocation[id] = Id(next.size());
            next.push_back(n);
        }
        root = relocation[root];
        nodes.swap(next);
        decltype(next){}.swap(next);
        held = retained;
        responses.resize(nodes.size());
        // Child actions precede parents. Preserve a complete marked response
        // only when its source, output and every marked child are live.
        if (keep_responses) {
            std::vector<Id> remap(actions.size(), 0);
            Id next_id = 1;
            const auto retain_limit = retained + (cap - retained) / 2;
            for (Id i = 1; i < actions.size(); ++i) {
                Action a = actions[i];
                if (!relocation[a.source] || !relocation[a.output] ||
                    (a.left && !remap[a.left]) || (a.right && !remap[a.right]))
                    continue;
                if (held + 640 > retain_limit ||
                    held + 640 + old_action_bytes + remap_bytes +
                            relocation.size() * sizeof(Id) >
                        cap)
                    break;
                a.source = relocation[a.source];
                a.output = relocation[a.output];
                a.left = remap[a.left];
                a.right = remap[a.right];
                charge(640);
                remap[i] = next_id;
                actions[next_id] = a;
                responses[a.source].set(a.slot, next_id++);
                ++work.retained_actions;
                work.peak_bytes = std::max(
                    work.peak_bytes, held + old_action_bytes + remap_bytes +
                                         relocation.size() * sizeof(Id));
            }
            actions.resize(next_id);
            // Capacity is retained by vector::resize. Account for it while
            // constructing the compact vector, or keep the original storage
            // charged (rather than claiming that it has been freed).
            if (actions.capacity() * sizeof(Action) > 320U * actions.size()) {
                if (held + old_action_bytes + remap_bytes +
                        relocation.size() * sizeof(Id) +
                        actions.size() * sizeof(Action) <=
                    cap) {
                    work.peak_bytes = std::max(
                        work.peak_bytes, held + old_action_bytes + remap_bytes +
                                             relocation.size() * sizeof(Id) +
                                             actions.size() * sizeof(Action));
                    std::vector<Action>(actions).swap(actions);
                } else {
                    decltype(actions){Action{}}.swap(actions);
                    responses.assign(nodes.size(), ResponseRow{});
                    held = retained;
                }
            }
        }
        decltype(relocation){}.swap(relocation);
        work.peak_bytes = std::max(work.peak_bytes, held);
        for (Id id = 1; id < nodes.size(); ++id) {
            const Node &n = nodes[id];
            if (n.left)
                join_ids.emplace(std::pair{n.left, n.right}, id);
            else if (n.size > 64)
                constant_ids.emplace(std::pair{n.size, unsigned(n.uniform)},
                                     id);
            else
                leaf_ids.emplace(LeafKey{unsigned(n.size), n.planes}, id);
        }
        ++work.reclaims;
    }
    template <typename Emit> void output(Emit emit) const {
        flatten(root, emit);
    }
};
} // namespace causal_add::border
#endif
