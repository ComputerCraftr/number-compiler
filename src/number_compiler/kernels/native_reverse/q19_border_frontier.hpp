#ifndef NUMBER_COMPILER_NATIVE_Q19_BORDER_FRONTIER_HPP
#define NUMBER_COMPILER_NATIVE_Q19_BORDER_FRONTIER_HPP

#include "../native_common/bitplane_word.hpp"
#include "../native_common/hash_mix.hpp"
#include "pair_half_kick.hpp"

#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <type_traits>
#include <unordered_map>
#include <utility>
#include <vector>

namespace causal_add::border {
using bitplane_word::Word;
using Planes = std::array<Word, 5>;
using Id = std::uint32_t;
using bitplane_word::ones;
using bitplane_word::reverse_bits;

// One of K0, K1, or identity. Composition is in spatial order.
constexpr unsigned pass = 2;
constexpr unsigned apply(unsigned port_f, unsigned port_x) {
    return port_f == pass ? port_x : port_f;
}
constexpr unsigned then(unsigned port_a, unsigned port_b) {
    return port_b == pass ? port_a : port_b;
}
struct Bilateral {
    unsigned forward = pass, backward = pass;
};
constexpr Bilateral join(Bilateral port_a, Bilateral port_b) {
    return {
        then(port_a.forward, port_b.forward),
        then(port_b.backward, port_a.backward),
    };
}
inline Word reversed(Word port_w, unsigned port_n) {
    return reverse_bits(port_w & ones(port_n)) >> (64U - port_n);
}
inline unsigned digit(const Planes &port_p, unsigned at) {
    unsigned port_v = 0;
    for (unsigned port_k = 0; port_k < 5; ++port_k) {
        port_v |= unsigned((port_p[port_k] >> at) & 1U) << port_k;
    }
    return port_v;
}
inline void put(Planes &port_p, unsigned at, unsigned port_v) {
    for (unsigned port_k = 0; port_k < 5; ++port_k) {
        port_p[port_k] |= Word((port_v >> port_k) & 1U) << at;
    }
}
inline Word greater(const Planes &port_p) {
    return port_p[4] | (port_p[3] & (port_p[1] | port_p[2]));
}
inline Word equal(const Planes &port_p) {
    return port_p[0] & ~port_p[1] & ~port_p[2] & port_p[3] & ~port_p[4];
}
inline Bilateral bilateral(const Planes &port_p, unsigned port_n) {
    const Word reset = ~equal(port_p) & ones(port_n), port_g = greater(port_p);
    if (reset == 0U) {
        return {};
    }
    return {
        unsigned((port_g >> unsigned(63 - std::countl_zero(reset))) & 1U),
        unsigned((port_g >> unsigned(std::countr_zero(reset))) & 1U),
    };
}
// Birth erases the reset sheet, but only after actual directed outgoing
// carries are selected.  The two skew EQ letters must remain distinct.
struct BirthMarker {
    int port_a, port_b;
};
constexpr BirthMarker birth_marker(unsigned port_s, unsigned port_f,
                                   unsigned port_b) {
    const int port_x = int(port_s) - (9 * int(port_f));
    const int delta = int(port_b) - int(port_f);
    return {port_x + delta, port_x - (10 * delta)};
}
// 9 is EQ, not the reset representative of zero.  Raw 18 represents
// marker 9.  For a reset-only constant marker the next interior is 2*x.
constexpr int reset_marker(unsigned port_s) {
    if (port_s == 9U) {
        return -1;
    }
    return int(port_s > 9U ? port_s - 9U : port_s);
}
inline Word coefficient_matches(const Planes &port_p, unsigned port_s) {
    Word match = ~Word{0};
    for (unsigned port_k = 0; port_k < 5; ++port_k) {
        match &= ((port_s & (1U << port_k)) != 0U) ? port_p[port_k]
                                                   : ~port_p[port_k];
    }
    return match;
}
inline Word reset_marker_matches(const Planes &port_p, unsigned port_x) {
    if (port_x == 0U) {
        return coefficient_matches(port_p, 0);
    }
    if (port_x == 9U) {
        return coefficient_matches(port_p, 18);
    }
    return coefficient_matches(port_p, port_x) |
           coefficient_matches(port_p, port_x + 9U);
}
// Complete correlated marker face for an already conditioned word. The
// fifth bit sign-extends -1; adjacent sums are exact in [0,18].
struct BirthFace {
    Planes port_a{}, port_b{};
};
inline BirthFace birth_face(const std::array<Word, 4> &base, Word port_g,
                            Word port_e, Word port_f, Word port_b, Word mask) {
    BirthFace out;
    Word carry = port_g;
    for (unsigned port_k = 0; port_k < 4; ++port_k) {
        const Word port_x = (base[port_k] ^ carry) & ~port_e & mask;
        out.port_a[port_k] = out.port_b[port_k] = port_x;
        carry &= base[port_k];
    }
    const Word skew_a = port_e & port_f & ~port_b,
               skew_b = port_e & port_b & ~port_f;
    out.port_a[0] |= port_e & ~port_b;
    out.port_b[0] |= port_e & ~port_f;
    out.port_a[1] |= port_e & (port_f ^ port_b);
    out.port_b[1] |= port_e & (port_f ^ port_b);
    out.port_a[2] |= skew_a;
    out.port_b[2] |= skew_b;
    out.port_a[3] |= port_e & ~(port_f & port_b);
    out.port_b[3] |= port_e & ~(port_f & port_b);
    out.port_a[4] = skew_a;
    out.port_b[4] = skew_b;
    return out;
}
inline Planes birth_output(const BirthFace &face, unsigned port_n,
                           unsigned first) {
    Planes output{};
    Word carry = 0;
    const Word mask = ones(port_n);
    for (unsigned port_k = 0; port_k < 5; ++port_k) {
        const Word port_a = face.port_a[port_k],
                   port_b = face.port_b[port_k] << 1U, port_x = port_a ^ port_b;
        output[port_k] =
            ((port_x ^ carry) & mask & ~Word{1}) | Word((first >> port_k) & 1U);
        carry = (port_a & port_b) | (port_x & carry);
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
leaf(const Planes &port_p, unsigned port_n, unsigned port_a, unsigned port_b,
     bool growth, unsigned prior) {
    const Word mask = ones(port_n), port_g = greater(port_p) & mask,
               port_e = equal(port_p) & mask;
    Word cin = (((port_g | port_e) + port_g + port_a) ^ port_e) & mask;
    const Word rg = reversed(port_g, port_n), re = reversed(port_e, port_n);
    Word back = reversed(((rg | re) + rg + port_b) ^ re, port_n);
    std::conditional_t<Marked, LeafResponse, Planes> response{};
    auto &output = [&]() -> Planes & {
        if constexpr (Marked) {
            return response.output;
        } else {
            return response;
        }
    }();
    if constexpr (Marked) {
        response.mark.incoming_low = cin;
        response.mark.incoming_high = back;
        response.mark.outgoing_low = port_g | (port_e & cin);
        response.mark.outgoing_high = port_g | (port_e & back);
    }
    const std::array<Word, 4> base{
        port_p[0],
        port_p[1] ^ port_g,
        port_p[2] ^ (~port_p[1] & port_g),
        port_p[3] ^ port_g ^ (~port_p[2] & ~port_p[1] & port_g),
    };
    const Word keep = ~(port_e & cin) & mask,
               keep_back = ~(port_e & back) & mask;
    // Marked recursive source actions use the normalized birth face, not
    // an intermediate decimal row. Keep exact digit/carry marks separately.
    // Unmarked SIMD leaves retain the equivalent lower-cost direct sum.
    if constexpr (Marked) {
        if (growth) {
            const auto face =
                birth_face(base, port_g, port_e, response.mark.outgoing_low,
                           response.mark.outgoing_high, mask);
            output = birth_output(
                face, port_n,
                unsigned(phase::digit(int(digit(port_p, 0)), int(port_a))) +
                    prior);
        }
    }
    Word sumcarry = 0;
    for (unsigned port_k = 0; port_k < 4; ++port_k) {
        const Word low = (base[port_k] ^ cin) & keep;
        const Word high = (base[port_k] ^ back) & keep_back;
        if constexpr (Marked) {
            response.mark.low[port_k] = low;
            response.mark.high[port_k] = high;
        }
        cin &= base[port_k];
        back &= base[port_k];
        if constexpr (Marked) {
            if (growth) {
                continue;
            }
        }
        const Word reflected =
            growth ? ((high << 1U) | ((prior >> port_k) & 1U)) & mask : high;
        const Word port_x = low ^ reflected;
        output[port_k] = port_x ^ sumcarry;
        sumcarry = (low & reflected) | (port_x & sumcarry);
    }
    if constexpr (Marked) {
        if (!growth) {
            output[4] = sumcarry;
        }
    } else {
        {
            output[4] = sumcarry;
        }
    }
    return response;
}
// A protected uniform interior is a closed local marked action. The
// nearest actual non-nine resets on both sides supply the two carry bits.
// No equality-nine run is admitted by this guard. The successor is even,
// hence remains a reset state. Growth only shifts the identical high digit.
struct UniformMark {
    unsigned carry, emitted, successor;
};
constexpr UniformMark uniform_mark(unsigned port_s) {
    const unsigned port_c = unsigned(port_s >= 10U),
                   port_d = (port_s + port_c) % 10U;
    return {port_c, port_d, 2U * port_d};
}
constexpr auto uniform_four = [] {
    std::array<unsigned, 19> out{};
    for (unsigned port_s = 0; port_s < 19; ++port_s) {
        if (port_s == 9U) {
            out[port_s] = 255;
            continue;
        }
        const auto port_a = uniform_mark(port_s).successor;
        const auto port_b = uniform_mark(port_a).successor;
        const auto port_c = uniform_mark(port_b).successor;
        out[port_s] = uniform_mark(port_c).successor;
    }
    return out;
}();
// Strong default admission: a uniform source, or a period within a native
// word whose cyclic interior has the same uniform successor for both growth
// alternatives. Check the entire acquired source, not an observed future.
// Arbitrary repeated grammars can still be exercised by the explicit audit
// mode; a repeat alone is not a safe performance prediction.
template <typename Read> unsigned uniformizing(Read read, std::size_t port_n) {
    if (port_n < 128) {
        return 0;
    }
    unsigned period = 0;
    for (unsigned port_p = 1; port_p <= 64; ++port_p) {
        bool matches = true;
        for (unsigned port_i = port_p; port_i < 128; ++port_i) {
            if (read(port_i) != read(port_i % port_p)) {
                matches = false;
                break;
            }
        }
        if (matches) {
            period = port_p;
            break;
        }
    }
    if (!period) {
        return 0;
    }
    if (period != 1) {
        std::array<unsigned, 64> lo{}, hi{};
        unsigned reset = 0;
        while (reset < period && read(reset) == 9) {
            ++reset;
        }
        if (reset == period) {
            return 0;
        }
        unsigned port_c = unsigned(read(reset) > 9);
        for (unsigned port_i = 1; port_i <= period; ++port_i) {
            const unsigned port_j = (reset + port_i) % period,
                           port_s = read(port_j);
            lo[port_j] = unsigned(phase::digit(int(port_s), int(port_c)));
            port_c = unsigned(phase::carry(int(port_s), int(port_c)));
        }
        port_c = unsigned(read(reset) > 9);
        for (unsigned port_i = 1; port_i <= period; ++port_i) {
            const unsigned port_j =
                               (reset + period - (port_i % period)) % period,
                           port_s = read(port_j);
            hi[port_j] = unsigned(phase::digit(int(port_s), int(port_c)));
            port_c = unsigned(phase::carry(int(port_s), int(port_c)));
        }
        const unsigned target = lo[0] + hi[0];
        if (target % 2U) {
            return 0;
        }
        for (unsigned port_i = 0; port_i < period; ++port_i) {
            if (lo[port_i] + hi[port_i] != target ||
                lo[port_i] + hi[(port_i + period - 1) % period] != target) {
                return 0;
            }
        }
    }
    for (std::size_t port_i = 128; port_i < port_n; ++port_i) {
        if (read(port_i) != read(port_i % period)) {
            return 0;
        }
    }
    return period;
}
struct Work {
    std::uint64_t hits = 0, joins = 0, leaves = 0, skipped_columns = 0,
                  nodes = 0, peak_bytes = 0, steps = 0, births = 0,
                  admission_columns = 0, reclaims = 0, retained_actions = 0,
                  marker_runs = 0;
};
struct Refused : std::exception {};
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
constexpr unsigned receiving_slot(unsigned port_a, unsigned port_b, bool growth,
                                  unsigned prior) {
    return growth ? 4U + (10U * ((2U * port_a) + port_b)) + prior
                  : (2U * port_a) + port_b;
}
struct ResponseRow {
    Word occupied = 0;
    std::vector<Id> values;
    Id get(unsigned slot) const {
        const Word bit = Word{1} << slot;
        return ((occupied & bit) != 0U)
                   ? values[static_cast<std::size_t>(
                         std::popcount(occupied & (bit - 1)))]
                   : 0;
    }
    void set(unsigned slot, Id id) {
        const Word bit = Word{1} << slot;
        const auto rank = std::popcount(occupied & (bit - 1));
        if ((occupied & bit) != 0U) {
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
        auto port_h = mix64(key.first);
        for (auto plane : key.second) {
            port_h = mix64(port_h ^ plane);
        }
        return std::size_t(port_h);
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
    void charge(std::uint64_t port_n) {
        if (port_n > cap - held) {
            throw Refused{};
        }
        held += port_n;
        work.peak_bytes = std::max(work.peak_bytes, held);
    }
    Id intern_leaf(unsigned port_n, const Planes &port_p) {
        const LeafKey key{port_n, port_p};
        if (const auto it = leaf_ids.find(key); it != leaf_ids.end()) {
            return it->second;
        }
        charge(512); // node/response-row capacity, hash key/bucket and
                     // allocator margin
        const Id id = Id(nodes.size());
        const unsigned first = digit(port_p, 0);
        const Word mask = ones(port_n);
        bool uniform = true;
        for (unsigned port_k = 0; port_k < 5; ++port_k) {
            uniform &= port_p[port_k] ==
                       ((((first >> port_k) & 1U) != 0U) ? mask : 0U);
        }
        const int port_x = reset_marker(first);
        const bool marker_uniform =
            port_x >= 0 &&
            (uniform ||
             (reset_marker_matches(port_p, unsigned(port_x)) & mask) == mask);
        nodes.push_back({
            0,
            0,
            port_n,
            first,
            digit(port_p, port_n - 1),
            bilateral(port_p, port_n),
            port_p,
            uniform ? int(first) : -1,
            marker_uniform ? port_x : -1,
        });
        responses.emplace_back();
        leaf_ids.emplace(key, id);
        ++work.nodes;
        return id;
    }
    Id intern_join(Id port_a, Id port_b) {
        const Node port_l = nodes[port_a], port_r = nodes[port_b];
        // Equal uniform children are one exact run action, not a binary tree
        // of identical physical copies. Width is geometric output extent.
        if (port_l.uniform >= 0 && port_l.uniform == port_r.uniform) {
            return constant(port_l.size + port_r.size,
                            unsigned(port_l.uniform));
        }
        const auto key = std::pair{port_a, port_b};
        if (const auto it = join_ids.find(key); it != join_ids.end()) {
            return it->second;
        }
        charge(512);
        const Id id = Id(nodes.size());
        nodes.push_back({
            port_a,
            port_b,
            port_l.size + port_r.size,
            port_l.first,
            port_r.last,
            join(port_l.ports, port_r.ports),
            {},
            port_l.uniform == port_r.uniform ? port_l.uniform : -1,
            port_l.marker == port_r.marker ? port_l.marker : -1,
        });
        responses.emplace_back();
        join_ids.emplace(key, id);
        ++work.nodes;
        return id;
    }
    template <typename Read>
    Id build(Read read, std::size_t start, std::size_t port_n) {
        if (port_n <= 64) {
            Planes port_p{};
            for (unsigned port_i = 0; port_i < port_n; ++port_i) {
                put(port_p, port_i, read(start + port_i));
            }
            work.admission_columns += port_n;
            return intern_leaf(unsigned(port_n), port_p);
        }
        const std::size_t blocks = (port_n - 1) / 64;
        const std::size_t split = 64 * std::bit_floor(blocks);
        const Id left = build(read, start, split);
        const Id right = build(read, start + split, port_n - split);
        return intern_join(left, right);
    }
    Id constant(std::size_t port_n, unsigned port_d) {
        if (port_n <= 64) {
            Planes port_p{};
            for (unsigned port_k = 0; port_k < 5; ++port_k) {
                if (((port_d >> port_k) & 1U) != 0U) {
                    port_p[port_k] = ones(unsigned(port_n));
                }
            }
            return intern_leaf(unsigned(port_n), port_p);
        }
        const auto key = std::pair{port_n, port_d};
        if (const auto it = constant_ids.find(key); it != constant_ids.end()) {
            return it->second;
        }
        charge(512);
        const Id id = Id(nodes.size());
        const unsigned port = port_d == 9 ? pass : unsigned(port_d > 9);
        nodes.push_back({
            0,
            0,
            port_n,
            port_d,
            port_d,
            {port, port},
            {},
            int(port_d),
            reset_marker(port_d),
        });
        responses.emplace_back();
        constant_ids.emplace(key, id);
        ++work.nodes;
        return id;
    }
    Id with_ends(std::size_t size, unsigned digit_value, unsigned first,
                 unsigned last) {
        struct Frame {
            std::size_t size;
            unsigned first, last;
            Id left;
            unsigned stage;
        };
        std::array<Frame, (sizeof(std::size_t) * 8) + 1> pending{};
        std::size_t depth = 1;
        pending[0] = {size, first, last, 0, 0};
        Id result = 0;
        while (depth != 0) {
            Frame &frame = pending[depth - 1];
            if (frame.stage == 1) {
                frame.left = result;
                frame.stage = 2;
                const auto split = 64 * std::bit_floor((frame.size - 1) / 64);
                const auto right_size = frame.size - split;
                if (right_size == 1) {
                    result = constant(1, frame.last);
                } else {
                    if (depth == pending.size()) {
                        throw Refused{};
                    }
                    pending[depth++] = {
                        right_size, digit_value, frame.last, 0, 0,
                    };
                    continue;
                }
            }
            if (frame.stage == 2) {
                result = intern_join(frame.left, result);
                --depth;
                continue;
            }
            if (frame.size == 0) {
                throw Refused{};
            }
            if (frame.first == digit_value && frame.last == digit_value) {
                result = constant(frame.size, digit_value);
            } else if (frame.size <= 64) {
                Planes planes = nodes[constant(frame.size, digit_value)].planes;
                for (unsigned bit = 0; bit < 5; ++bit) {
                    planes[bit] = (planes[bit] & ~Word(1)) |
                                  Word((frame.first >> bit) & 1U);
                    const Word tail = Word(1) << (frame.size - 1);
                    planes[bit] =
                        (planes[bit] & ~tail) |
                        (((frame.last >> bit) & 1U) != 0U ? tail : 0U);
                }
                result = intern_leaf(unsigned(frame.size), planes);
            } else {
                const auto split = 64 * std::bit_floor((frame.size - 1) / 64);
                frame.stage = 1;
                if (depth == pending.size()) {
                    throw Refused{};
                }
                pending[depth++] = {split, frame.first, digit_value, 0, 0};
                continue;
            }
            --depth;
        }
        return result;
    }
    Id transform(Id id, unsigned port_a, unsigned port_b, bool growth,
                 unsigned prior) {
        const auto slot = receiving_slot(port_a, port_b, growth, prior);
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
            const unsigned port_d = unsigned(2 * source.marker);
            const unsigned first =
                unsigned(phase::digit(int(source.first), int(port_a))) + prior;
            result.output = with_ends(source.size, port_d, first, port_d);
            result.marker_run = true;
            result.inlet_low = port_a;
            result.inlet_high = port_b;
            result.growth = true;
            result.prior_high = prior;
            ++work.joins;
            ++work.marker_runs;
            work.skipped_columns += source.size;
        } else if (source.size > 64 && source.uniform >= 0) {
            const int port_s = source.uniform;
            const unsigned al = port_s == 9 ? port_a : unsigned(port_s > 9);
            const unsigned br = port_s == 9 ? port_b : unsigned(port_s > 9);
            const unsigned low = unsigned(phase::digit(port_s, int(al)));
            const unsigned high = unsigned(phase::digit(port_s, int(br)));
            const unsigned first = unsigned(phase::digit(port_s, int(port_a))) +
                                   (growth ? prior : high);
            const unsigned last =
                low +
                (growth ? high : unsigned(phase::digit(port_s, int(port_b))));
            result.output = with_ends(source.size, low + high, first, last);
            result.uniform = port_s;
            result.inlet_low = port_a;
            result.inlet_high = port_b;
            result.growth = growth;
            result.prior_high = growth ? prior : 0;
            ++work.joins;
            work.skipped_columns += source.size;
        } else if (source.left == 0U) {
            const auto response = leaf(source.planes, unsigned(source.size),
                                       port_a, port_b, growth, prior);
            result.output = intern_leaf(unsigned(source.size), response.output);
            result.mark = response.mark;
            ++work.leaves;
        } else {
            const Node port_l = nodes[source.left],
                       port_r = nodes[source.right];
            const unsigned a_mid = apply(port_l.ports.forward, port_a);
            const unsigned b_mid = apply(port_r.ports.backward, port_b);
            const unsigned high =
                unsigned(phase::digit(int(port_l.last), int(b_mid)));
            result.left = transform(source.left, port_a, b_mid, growth, prior);
            result.right = transform(source.right, a_mid, port_b, growth, high);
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
    Id append(Id id, unsigned port_d) {
        // Each descent takes the canonical right suffix, at most one per
        // bit of size_t. Retain left siblings until the result is known.
        std::array<Id, (sizeof(std::size_t) * 8) + 1> lefts{};
        std::size_t depth = 0;
        Id result = 0;
        while (result == 0) {
            const Node node = nodes[id];
            if (node.uniform >= 0 && unsigned(node.uniform) == port_d) {
                result = constant(node.size + 1, port_d);
            } else if (node.size < 64) {
                Planes planes = node.planes;
                put(planes, unsigned(node.size), port_d);
                result = intern_leaf(unsigned(node.size + 1), planes);
            } else if (node.size > 64) {
                const auto left_size =
                    node.left != 0U ? nodes[node.left].size
                                    : 64 * std::bit_floor((node.size - 1) / 64);
                const auto right_size = node.size - left_size;
                if (left_size != right_size) {
                    const auto left =
                        node.left != 0U
                            ? node.left
                            : constant(left_size, unsigned(node.uniform));
                    const auto right =
                        node.right != 0U
                            ? node.right
                            : constant(right_size, unsigned(node.uniform));
                    if (depth == lefts.size()) {
                        throw Refused{};
                    }
                    lefts[depth++] = left;
                    id = right;
                    continue;
                }
            }
            if (result == 0) {
                Planes planes{};
                put(planes, 0, port_d);
                result = intern_join(id, intern_leaf(1, planes));
            }
        }
        while (depth != 0) {
            result = intern_join(lefts[--depth], result);
        }
        return result;
    }
    template <typename Emit> void flatten(Id id, Emit &emit) const {
        const Node &port_n = nodes[id];
        if (port_n.uniform >= 0) {
            // Only the requested final physical publication expands a run.
            for (std::size_t port_i = 0; port_i < port_n.size; ++port_i) {
                emit(unsigned(port_n.uniform));
            }
        } else if (port_n.left) {
            flatten(port_n.left, emit);
            flatten(port_n.right, emit);
        } else {
            {
                for (unsigned port_i = 0; port_i < port_n.size; ++port_i) {
                    emit(digit(port_n.planes, port_i));
                }
            }
        }
    }

  public:
    Id root = 0;
    int center;
    Bank(std::uint64_t bytes, Work &port_w, int middle)
        : cap(bytes), work(port_w), center(middle) {
        charge(1024);
    }
    template <typename Read>
    bool admit(Read read, std::size_t size, bool require_sharing = true) {
        if (!size) {
            return false;
        }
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
        auto build_repeat = [&](auto &self, std::size_t port_n,
                                unsigned offset) -> Id {
            const auto key = std::pair{port_n, offset};
            if (const auto it = memo.find(key); it != memo.end()) {
                return it->second;
            }
            Id id;
            if (port_n <= 64) {
                Planes port_p{};
                for (unsigned port_i = 0; port_i < port_n; ++port_i) {
                    put(port_p, port_i, read((offset + port_i) % period));
                }
                id = intern_leaf(unsigned(port_n), port_p);
            } else {
                const auto split = 64 * std::bit_floor((port_n - 1) / 64);
                const Id port_l = self(self, split, offset);
                const Id port_r = self(self, port_n - split,
                                       unsigned((offset + split) % period));
                id = intern_join(port_l, port_r);
            }
            charge(128);
            memo.emplace(key, id);
            return id;
        };
        root = build_repeat(build_repeat, size, 0);
    }
    void step() {
        const Node port_n = nodes[root];
        const unsigned middle_in = apply(port_n.ports.forward, 0);
        const unsigned total =
            center < 0 ? middle_in : unsigned(2 * center) + middle_in;
        const unsigned port_b = center < 0 ? middle_in : total / 10;
        const unsigned middle_digit = total % 10;
        const bool birth = apply(port_n.ports.backward, port_b) != 0;
        const auto last_marker =
            birth_marker(port_n.last, middle_in,
                         unsigned(phase::carry(int(port_n.last), int(port_b))));
        Id next =
            actions[transform(root, 0, port_b, birth, birth ? 1U : 0U)].output;
        int next_center = center < 0 ? -1 : int(middle_digit);
        if (birth) {
            if (center < 0) {
                {
                    next_center = last_marker.port_b;
                }
            } else {
                const int sum =
                    last_marker.port_b + (2 * center) - (9 * int(center >= 5));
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
        const std::uint64_t scratch = 1024U +
                                      (nodes.capacity() * sizeof(Node)) +
                                      (nodes.size() * sizeof(Id));
        if (scratch > cap) {
            throw Refused{};
        }
        std::vector<Id> relocation(nodes.size(), 0);
        constexpr Id marked = ~Id(0);
        std::size_t live = 0;
        // Interned children always precede their parent. Scan backwards so
        // every reachable child is marked before its own row is inspected.
        relocation[root] = marked;
        for (Id id = root; id != 0; --id) {
            if (relocation[id] != marked) {
                continue;
            }
            ++live;
            const Node &node = nodes[id];
            if (node.left != 0U) {
                relocation[node.left] = marked;
                relocation[node.right] = marked;
            }
        }
        const std::uint64_t compact_peak =
            scratch + ((live + 1) * sizeof(Node));
        const std::uint64_t retained = 1024U + (512U * live);
        const auto old_action_bytes = actions.capacity() * sizeof(Action);
        const auto remap_bytes = actions.size() * sizeof(Id);
        if (!keep_responses || compact_peak > cap || retained > cap ||
            old_action_bytes + remap_bytes >
                cap - std::max(compact_peak, retained)) {
            decltype(actions){Action{}}.swap(actions);
            keep_responses = false;
        }
        if (compact_peak > cap || retained > cap) {
            throw Refused{};
        }
        work.peak_bytes =
            std::max(work.peak_bytes,
                     compact_peak +
                         (keep_responses ? old_action_bytes + remap_bytes : 0));
        std::vector<Node> next;
        next.reserve(live + 1);
        next.push_back(Node{});
        // Children precede parents in the original interner.
        for (Id id = 1; id < nodes.size(); ++id) {
            if (relocation[id] != marked) {
                continue;
            }
            Node port_n = nodes[id];
            if (port_n.left != 0U) {
                port_n.left = relocation[port_n.left];
                port_n.right = relocation[port_n.right];
            }
            relocation[id] = Id(next.size());
            next.push_back(port_n);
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
            const auto retain_limit = retained + ((cap - retained) / 2);
            for (Id port_i = 1; port_i < actions.size(); ++port_i) {
                Action port_a = actions[port_i];
                if ((relocation[port_a.source] == 0U) ||
                    (relocation[port_a.output] == 0U) ||
                    ((port_a.left != 0U) && (remap[port_a.left] == 0U)) ||
                    ((port_a.right != 0U) && (remap[port_a.right] == 0U))) {
                    continue;
                }
                if (held + 640 > retain_limit ||
                    held + 640 + old_action_bytes + remap_bytes +
                            (relocation.size() * sizeof(Id)) >
                        cap) {
                    break;
                }
                port_a.source = relocation[port_a.source];
                port_a.output = relocation[port_a.output];
                port_a.left = remap[port_a.left];
                port_a.right = remap[port_a.right];
                charge(640);
                remap[port_i] = next_id;
                actions[next_id] = port_a;
                responses[port_a.source].set(port_a.slot, next_id++);
                ++work.retained_actions;
                work.peak_bytes = std::max(
                    work.peak_bytes, held + old_action_bytes + remap_bytes +
                                         (relocation.size() * sizeof(Id)));
            }
            actions.resize(next_id);
            // Capacity is retained by vector::resize. Account for it while
            // constructing the compact vector, or keep the original storage
            // charged (rather than claiming that it has been freed).
            if (actions.capacity() * sizeof(Action) > 320U * actions.size()) {
                if (held + old_action_bytes + remap_bytes +
                        (relocation.size() * sizeof(Id)) +
                        (actions.size() * sizeof(Action)) <=
                    cap) {
                    work.peak_bytes = std::max(
                        work.peak_bytes, held + old_action_bytes + remap_bytes +
                                             (relocation.size() * sizeof(Id)) +
                                             (actions.size() * sizeof(Action)));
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
            const Node &port_n = nodes[id];
            if (port_n.left != 0U) {
                join_ids.emplace(std::pair{port_n.left, port_n.right}, id);
            } else if (port_n.size > 64) {
                constant_ids.emplace(
                    std::pair{port_n.size, unsigned(port_n.uniform)}, id);
            } else {
                leaf_ids.emplace(LeafKey{unsigned(port_n.size), port_n.planes},
                                 id);
            }
        }
        ++work.reclaims;
    }
    template <typename Emit> void output(Emit emit) const {
        flatten(root, emit);
    }
};
} // namespace causal_add::border
#endif
