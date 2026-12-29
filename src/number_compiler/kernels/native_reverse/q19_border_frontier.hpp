#ifndef NUMBER_COMPILER_NATIVE_Q19_BORDER_FRONTIER_HPP
#define NUMBER_COMPILER_NATIVE_Q19_BORDER_FRONTIER_HPP

#include "../native_common/hash_mix.hpp"
#include "pair_half_kick.hpp"
#include "q19_border_leaves.hpp"

#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <unordered_map>
#include <utility>
#include <vector>

namespace causal_add::border {
inline constexpr int frontier_constant_action_budget_bytes = 640;
inline constexpr unsigned frontier_constant_action_capacity_factor = 320U;
inline constexpr int frontier_constant_bank_budget_bytes = 1024;
inline constexpr int frontier_constant_bits_per_byte = 8;
inline constexpr unsigned frontier_constant_decimal_base_u = 10U;
inline constexpr int frontier_constant_node_budget_bytes = 512;
inline constexpr int frontier_constant_plane_count = 5;
inline constexpr int frontier_constant_sample_columns = 128;
inline constexpr int frontier_constant_word_bits_i = 64;
inline constexpr int frontier_constant_word_last_bit = 63;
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
    return growth ? 4U +
                        (frontier_constant_decimal_base_u *
                         ((2U * port_a) + port_b)) +
                        prior
                  : (2U * port_a) + port_b;
}
struct ResponseEntry {
    unsigned slot;
    Id id;
};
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
    void set(ResponseEntry entry) {
        const auto [slot, id] = entry;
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
        charge(
            frontier_constant_node_budget_bytes); // node/response-row capacity,
                                                  // hash key/bucket and
                                                  // allocator margin
        const Id id = Id(nodes.size());
        const unsigned first = digit(port_p, 0);
        const Word mask = ones(port_n);
        bool uniform = true;
        for (unsigned port_k = 0; port_k < frontier_constant_plane_count;
             ++port_k) {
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
        const Node port_l = nodes[port_a];
        const Node port_r = nodes[port_b];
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
        charge(frontier_constant_node_budget_bytes);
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
    Id build(Read read, std::size_t start, std::size_t size) {
        struct Frame {
            std::size_t start, size;
            Id left;
            unsigned stage;
        };
        std::array<Frame,
                   (sizeof(std::size_t) * frontier_constant_bits_per_byte) + 1>
            pending{};
        std::size_t depth = 1;
        pending[0] = {start, size, 0, 0};
        Id result = 0;
        while (depth != 0) {
            Frame &frame = pending[depth - 1];
            if (frame.stage == 1) {
                frame.left = result;
                frame.stage = 2;
                const auto split = 64 * std::bit_floor((frame.size - 1) / 64);
                if (depth == pending.size()) {
                    throw Refused{};
                }
                pending[depth++] = {
                    frame.start + split,
                    frame.size - split,
                    0,
                    0,
                };
            } else if (frame.stage == 2) {
                result = intern_join(frame.left, result);
                --depth;
            } else if (frame.size <= frontier_constant_word_bits_i) {
                Planes planes{};
                for (unsigned index = 0; index < frame.size; ++index) {
                    put(planes, index, read(frame.start + index));
                }
                work.admission_columns += frame.size;
                result = intern_leaf(unsigned(frame.size), planes);
                --depth;
            } else {
                const auto split = 64 * std::bit_floor((frame.size - 1) / 64);
                frame.stage = 1;
                if (depth == pending.size()) {
                    throw Refused{};
                }
                pending[depth++] = {frame.start, split, 0, 0};
            }
        }
        return result;
    }
    Id constant(std::size_t port_n, unsigned port_d) {
        if (port_n <= frontier_constant_word_bits_i) {
            Planes port_p{};
            for (unsigned port_k = 0; port_k < frontier_constant_plane_count;
                 ++port_k) {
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
        charge(frontier_constant_node_budget_bytes);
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
    struct EndDigits {
        std::size_t size;
        unsigned digit_value;
        unsigned first;
        unsigned last;
    };
    Id endpoints_leaf(EndDigits args) {
        const auto [size, digit_value, first, last] = args;
        Planes planes = nodes[constant(size, digit_value)].planes;
        for (unsigned bit = 0; bit < frontier_constant_plane_count; ++bit) {
            planes[bit] = (planes[bit] & ~Word(1)) | Word((first >> bit) & 1U);
            const Word tail = Word(1) << (size - 1);
            planes[bit] = (planes[bit] & ~tail) |
                          (((last >> bit) & 1U) != 0U ? tail : 0U);
        }
        return intern_leaf(unsigned(size), planes);
    }
    Id with_ends(EndDigits args) {
        const auto [size, digit_value, first, last] = args;
        struct Frame {
            std::size_t size;
            unsigned first, last;
            Id left;
            unsigned stage;
        };
        std::array<Frame,
                   (sizeof(std::size_t) * frontier_constant_bits_per_byte) + 1>
            pending{};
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
            } else if (frame.size <= frontier_constant_word_bits_i) {
                result = endpoints_leaf(
                    {frame.size, digit_value, frame.first, frame.last});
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
    struct TransformFrame {
        Id source, left;
        unsigned inlet_low, inlet_high, prior, stage;
        unsigned right_low, right_prior;
    };
    bool analytic_action(const TransformFrame &frame, const Node &source,
                         Action &result, bool growth) {
        if (growth && source.marker >= 0 && source.uniform < 0) {
            const unsigned value = unsigned(2 * source.marker);
            const unsigned first =
                unsigned(
                    phase::digit(int(source.first), int(frame.inlet_low))) +
                frame.prior;
            result.output = with_ends({source.size, value, first, value});
            result.marker_run = true;
            result.inlet_low = frame.inlet_low;
            result.inlet_high = frame.inlet_high;
            result.growth = true;
            result.prior_high = frame.prior;
            ++work.joins;
            ++work.marker_runs;
            work.skipped_columns += source.size;
        } else if (source.size > frontier_constant_word_bits_i &&
                   source.uniform >= 0) {
            const int symbol = source.uniform;
            const unsigned low_carry =
                symbol == 9 ? frame.inlet_low : unsigned(symbol > 9);
            const unsigned high_carry =
                symbol == 9 ? frame.inlet_high : unsigned(symbol > 9);
            const unsigned low = unsigned(phase::digit(symbol, int(low_carry)));
            const unsigned high =
                unsigned(phase::digit(symbol, int(high_carry)));
            const unsigned first =
                unsigned(phase::digit(symbol, int(frame.inlet_low))) +
                (growth ? frame.prior : high);
            const unsigned last =
                low +
                (growth
                     ? high
                     : unsigned(phase::digit(symbol, int(frame.inlet_high))));
            result.output = with_ends({source.size, low + high, first, last});
            result.uniform = symbol;
            result.inlet_low = frame.inlet_low;
            result.inlet_high = frame.inlet_high;
            result.growth = growth;
            result.prior_high = growth ? frame.prior : 0;
            ++work.joins;
            work.skipped_columns += source.size;
        } else {
            return false;
        }
        return true;
    }
    Id transform(Id source_id, unsigned inlet_low, unsigned inlet_high,
                 bool growth, unsigned prior_high) {
        std::array<TransformFrame,
                   (sizeof(std::size_t) * frontier_constant_bits_per_byte) + 1>
            pending{};
        std::size_t depth = 1;
        pending[0] = {source_id, 0, inlet_low, inlet_high, prior_high, 0, 0, 0};
        Id completed = 0;
        while (depth != 0) {
            TransformFrame &frame = pending[depth - 1];
            const auto slot = receiving_slot(frame.inlet_low, frame.inlet_high,
                                             growth, frame.prior);
            const Node source = nodes[frame.source];
            Action result;
            if (frame.stage == 0) {
                if (const Id hit = responses[frame.source].get(slot)) {
                    ++work.hits;
                    work.skipped_columns += source.size;
                    completed = hit;
                    --depth;
                    continue;
                }
                if (analytic_action(frame, source, result, growth)) {
                    // The exact marked action was admitted by the source.
                } else if (source.left == 0U) {
                    const auto response = leaf(
                        source.planes, unsigned(source.size), frame.inlet_low,
                        frame.inlet_high, growth, frame.prior);
                    result.output =
                        intern_leaf(unsigned(source.size), response.output);
                    result.mark = response.mark;
                    ++work.leaves;
                } else {
                    const Node left = nodes[source.left];
                    const Node right = nodes[source.right];
                    frame.right_low =
                        apply(left.ports.forward, frame.inlet_low);
                    const unsigned middle =
                        apply(right.ports.backward, frame.inlet_high);
                    frame.right_prior =
                        unsigned(phase::digit(int(left.last), int(middle)));
                    frame.stage = 1;
                    if (depth == pending.size()) {
                        throw Refused{};
                    }
                    pending[depth++] = {
                        source.left, 0, frame.inlet_low, middle, frame.prior, 0,
                        0,           0,
                    };
                    continue;
                }
            } else if (frame.stage == 1) {
                frame.left = completed;
                frame.stage = 2;
                if (depth == pending.size()) {
                    throw Refused{};
                }
                pending[depth++] = {
                    source.right,
                    0,
                    frame.right_low,
                    frame.inlet_high,
                    frame.right_prior,
                    0,
                    0,
                    0,
                };
                continue;
            } else {
                result.left = frame.left;
                result.right = completed;
                result.output = intern_join(actions[result.left].output,
                                            actions[result.right].output);
                ++work.joins;
            }
            charge(frontier_constant_action_budget_bytes);
            completed = Id(actions.size());
            result.source = frame.source;
            result.slot = slot;
            actions.push_back(result);
            responses[frame.source].set({slot, completed});
            --depth;
        }
        return completed;
    }
    struct AppendDigit {
        Id id;
        unsigned port_d;
    };
    bool append_descend(
        const Node &node, Id &id,
        std::array<Id, (sizeof(std::size_t) * frontier_constant_bits_per_byte) +
                           1> &lefts,
        std::size_t &depth) {
        const auto left_size = node.left != 0U
                                   ? nodes[node.left].size
                                   : 64 * std::bit_floor((node.size - 1) / 64);
        const auto right_size = node.size - left_size;
        if (left_size != right_size) {
            const auto left = node.left != 0U
                                  ? node.left
                                  : constant(left_size, unsigned(node.uniform));
            const auto right =
                node.right != 0U ? node.right
                                 : constant(right_size, unsigned(node.uniform));
            if (depth == lefts.size()) {
                throw Refused{};
            }
            lefts[depth++] = left;
            id = right;
            return true;
        }
        return false;
    }
    Id append(AppendDigit args) {
        auto [id, port_d] = args;
        // Each descent takes the canonical right suffix, at most one per
        // bit of size_t. Retain left siblings until the result is known.
        std::array<Id,
                   (sizeof(std::size_t) * frontier_constant_bits_per_byte) + 1>
            lefts{};
        std::size_t depth = 0;
        Id result = 0;
        while (result == 0) {
            const Node node = nodes[id];
            if (node.uniform >= 0 && unsigned(node.uniform) == port_d) {
                result = constant(node.size + 1, port_d);
            } else if (node.size < frontier_constant_word_bits_i) {
                Planes planes = node.planes;
                put(planes, unsigned(node.size), port_d);
                result = intern_leaf(unsigned(node.size + 1), planes);
            } else if (node.size > frontier_constant_word_bits_i &&
                       append_descend(node, id, lefts, depth)) {
                continue;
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
    template <typename Emit> void flatten(Id root_id, Emit &emit) const {
        // Preflight the bounded stack before emitting anything, so refusal
        // cannot leave a partially published destination.
        for (unsigned pass_index = 0; pass_index < 2; ++pass_index) {
            std::array<
                Id, (sizeof(std::size_t) * frontier_constant_bits_per_byte) + 1>
                pending{};
            std::size_t count = 1;
            pending[0] = root_id;
            while (count != 0) {
                const Node &node = nodes[pending[--count]];
                if (node.uniform >= 0) {
                    if (pass_index != 0) {
                        for (std::size_t index = 0; index < node.size;
                             ++index) {
                            emit(unsigned(node.uniform));
                        }
                    }
                } else if (node.left != 0U) {
                    if (count + 2 > pending.size()) {
                        throw Refused{};
                    }
                    pending[count++] = node.right;
                    pending[count++] = node.left;
                } else if (pass_index != 0) {
                    for (unsigned index = 0; index < node.size; ++index) {
                        emit(digit(node.planes, index));
                    }
                }
            }
        }
    }

  public:
    Id root = 0;
    int center;
    Bank(std::uint64_t bytes, Work &port_w, int middle)
        : cap(bytes), work(port_w), center(middle) {
        charge(frontier_constant_bank_budget_bytes);
    }
    template <typename Read>
    bool admit(Read read, std::size_t size, bool require_sharing = true) {
        if (!size) {
            return false;
        }
        root = build(read, 0, size);
        // The literal source is acquired once. Do not open an action for
        // each occurrence to decide whether the grammar has repeated leaves.
        return !require_sharing ||
               leaf_ids.size() < (size + frontier_constant_word_last_bit) /
                                     frontier_constant_word_bits_i;
    }
    // The caller has compared every acquired symbol with this period.
    // Compile the proven repeat by phase and subtree length rather than
    // re-reading its physical copies. Constant words use the same DAG bank.
    struct PeriodicExtent {
        std::size_t size;
        unsigned period;
    };
    template <typename Read>
    void admit_period(Read read, PeriodicExtent extent) {
        const auto [size, period] = extent;
        if (period == 1) {
            root = constant(size, read(0));
            return;
        }
        std::unordered_map<std::pair<std::size_t, unsigned>, Id, PairHash> memo;
        struct Frame {
            std::size_t size;
            unsigned offset, stage;
            Id left;
        };
        std::array<Frame,
                   (sizeof(std::size_t) * frontier_constant_bits_per_byte) + 1>
            pending{};
        std::size_t depth = 1;
        pending[0] = {size, 0, 0, 0};
        Id result = 0;
        while (depth != 0) {
            Frame &frame = pending[depth - 1];
            const auto key = std::pair{frame.size, frame.offset};
            if (frame.stage == 0) {
                if (const auto found = memo.find(key); found != memo.end()) {
                    result = found->second;
                    --depth;
                    continue;
                }
                if (frame.size <= frontier_constant_word_bits_i) {
                    Planes planes{};
                    for (unsigned index = 0; index < frame.size; ++index) {
                        put(planes, index,
                            read((frame.offset + index) % period));
                    }
                    result = intern_leaf(unsigned(frame.size), planes);
                } else {
                    const auto split =
                        64 * std::bit_floor((frame.size - 1) / 64);
                    frame.stage = 1;
                    if (depth == pending.size()) {
                        throw Refused{};
                    }
                    pending[depth++] = {split, frame.offset, 0, 0};
                    continue;
                }
            } else if (frame.stage == 1) {
                frame.left = result;
                frame.stage = 2;
                const auto split = 64 * std::bit_floor((frame.size - 1) / 64);
                if (depth == pending.size()) {
                    throw Refused{};
                }
                pending[depth++] = {
                    frame.size - split,
                    unsigned((frame.offset + split) % period),
                    0,
                    0,
                };
                continue;
            } else {
                result = intern_join(frame.left, result);
            }
            charge(frontier_constant_sample_columns);
            memo.emplace(key, result);
            --depth;
        }
        root = result;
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
                next = append({next, unsigned(sum)});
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
    struct RetainBudget {
        std::uint64_t retained;
        std::size_t old_action_bytes;
        std::size_t remap_bytes;
    };
    void retain_actions(const std::vector<Id> &relocation,
                        RetainBudget budget) {
        const auto [retained, old_action_bytes, remap_bytes] = budget;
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
            if (held + frontier_constant_action_budget_bytes > retain_limit ||
                held + frontier_constant_action_budget_bytes +
                        old_action_bytes + remap_bytes +
                        (relocation.size() * sizeof(Id)) >
                    cap) {
                break;
            }
            port_a.source = relocation[port_a.source];
            port_a.output = relocation[port_a.output];
            port_a.left = remap[port_a.left];
            port_a.right = remap[port_a.right];
            charge(frontier_constant_action_budget_bytes);
            remap[port_i] = next_id;
            actions[next_id] = port_a;
            responses[port_a.source].set({port_a.slot, next_id++});
            ++work.retained_actions;
            work.peak_bytes = std::max(work.peak_bytes,
                                       held + old_action_bytes + remap_bytes +
                                           (relocation.size() * sizeof(Id)));
        }
        actions.resize(next_id);
        // Capacity is retained by vector::resize. Account for it while
        // constructing the compact vector, or keep the original storage
        // charged (rather than claiming that it has been freed).
        if (actions.capacity() * sizeof(Action) >
            frontier_constant_action_capacity_factor * actions.size()) {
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
            retain_actions(relocation,
                           {retained, old_action_bytes, remap_bytes});
        }
        decltype(relocation){}.swap(relocation);
        work.peak_bytes = std::max(work.peak_bytes, held);
        for (Id id = 1; id < nodes.size(); ++id) {
            const Node &port_n = nodes[id];
            if (port_n.left != 0U) {
                join_ids.emplace(std::pair{port_n.left, port_n.right}, id);
            } else if (port_n.size > frontier_constant_word_bits_i) {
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
