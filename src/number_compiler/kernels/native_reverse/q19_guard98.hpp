#ifndef NUMBER_COMPILER_NATIVE_Q19_GUARD98_HPP
#define NUMBER_COMPILER_NATIVE_Q19_GUARD98_HPP

#include "causal_add.hpp"
#include "pair_half_kick.hpp"
#include "phase_diagonal.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <stdexcept>
#include <unordered_map>
#include <vector>

namespace causal_add::guard98_detail {
using U = std::uint64_t;
using I = std::uint32_t;
using Byte = std::uint8_t;
using Word = std::vector<Byte>;
using phase::carry;
inline void require(bool valid, const char *message) {
    if (!valid) {
        throw std::runtime_error(message);
    }
}
// Guard-only canonical residuals. Terminal bitsets are distinct from
// nonterminal IDs; a child with a constant answer has no observable ports.
inline constexpr I TERMINAL = I(1) << 31U;
inline I leaf(I result) { return TERMINAL | result; }
inline bool terminal(I id) { return bool(id & TERMINAL); }
struct Edge {
    I child;
    Byte a, v;
};
struct GuardKey {
    int h;
    Edge e[2];
    bool operator==(const GuardKey &other) const {
        return h == other.h && e[0].child == other.e[0].child &&
               e[0].a == other.e[0].a && e[0].v == other.e[0].v &&
               e[1].child == other.e[1].child && e[1].a == other.e[1].a &&
               e[1].v == other.e[1].v;
    }
};
struct GuardHash {
    std::size_t operator()(const GuardKey &key) const {
        U hash = U(key.h);
        for (const auto &edge : key.e) {
            hash = (hash * 0x9e3779b97f4a7c15ULL) ^
                   ((U(edge.child) << 8U) | (U(edge.a) << 4U) | edge.v);
        }
        return std::size_t(hash ^ (hash >> 32U));
    }
};
class Guard {
    struct AppendFrame {
        U key;
        I id;
        int symbol;
        int next_edge = 0;
        GuardKey output;
    };
    struct AtomEdge {
        int target;
        Byte carry;
        Byte digit;
    };

    bool endpoint;
    U cap;
    std::vector<GuardKey> nodes;
    std::vector<I> masks;
    std::unordered_map<GuardKey, I, GuardHash> interned;
    std::unordered_map<U, I> memo;
    std::vector<std::array<I, 19>> atom;
    std::vector<AppendFrame> pending;

    static AtomEdge atom_edge(int sum, int branch, bool birth) {
        const int forward = carry(sum, branch);
        if (!birth && forward == 0) {
            return {-1, 0, 0};
        }
        const int inlet = static_cast<int>(birth);
        const auto gate =
            phase::cell(sum, inlet, branch, birth ? 8 + forward : 0);
        return {gate.next, gate.forward, Byte(birth ? gate.high : 0)};
    }

    static I symbol_bit(int sum) { return I{1} << unsigned(sum); }

    I prepare_atom(int height, Byte source) {
        // Close the selected root under its two ordered carries before
        // allocating any guard nodes. Each child has strictly lower height.
        std::vector<I> needed(atom.size());
        needed.back() = symbol_bit(source);
        for (int depth = height; depth > 0; --depth) {
            const bool birth = depth % 2 == 0;
            for (I bits = needed[std::size_t(depth)]; bits != 0;
                 bits &= bits - 1U) {
                const int sum = std::countr_zero(bits);
                for (int branch = 0; branch < 2; ++branch) {
                    const int target = atom_edge(sum, branch, birth).target;
                    if (target >= 0) {
                        needed[std::size_t(depth - 1)] |= symbol_bit(target);
                    }
                }
            }
        }
        for (I bits = needed.front(); bits != 0; bits &= bits - 1U) {
            const int sum = std::countr_zero(bits);
            atom[0][std::size_t(sum)] =
                leaf(symbol_bit(endpoint ? sum + 1 : 1));
        }
        for (int depth = 1; depth <= height; ++depth) {
            const bool birth = depth % 2 == 0;
            for (I bits = needed[std::size_t(depth)]; bits != 0;
                 bits &= bits - 1U) {
                const int sum = std::countr_zero(bits);
                GuardKey key{depth, {}};
                for (int branch = 0; branch < 2; ++branch) {
                    const AtomEdge edge = atom_edge(sum, branch, birth);
                    if (edge.target < 0) {
                        key.e[branch] = {leaf(1), 0, 0};
                    } else {
                        key.e[branch] = {
                            atom[std::size_t(depth - 1)]
                                [std::size_t(edge.target)],
                            edge.carry,
                            edge.digit,
                        };
                    }
                }
                atom[std::size_t(depth)][std::size_t(sum)] = intern(key);
            }
        }
        return atom.back()[source];
    }
    I mask(I id) const { return terminal(id) ? (id & ~TERMINAL) : masks[id]; }
    I intern(GuardKey key) {
        if (key.e[0].child == key.e[1].child && terminal(key.e[0].child)) {
            return key.e[0].child;
        }
        for (auto &edge : key.e) {
            if (terminal(edge.child)) {
                edge.a = 0;
                edge.v = 0;
            }
        }
        auto it = interned.find(key);
        if (it != interned.end()) {
            return it->second;
        }
        require(nodes.size() + memo.size() + pending.size() < cap,
                "conditional guard quotient budget exceeded");
        I id = I(nodes.size());
        nodes.push_back(key);
        masks.push_back(mask(key.e[0].child) | mask(key.e[1].child));
        interned.emplace(key, id);
        return id;
    }
    I append(I id, int input_symbol) {
        if (terminal(id)) {
            return id;
        }
        const U initial_key = (U(id) * 19) + U(input_symbol);
        if (auto found = memo.find(initial_key); found != memo.end()) {
            return found->second;
        }

        auto push = [&](U key, I child, int symbol) {
            require(nodes.size() + memo.size() + pending.size() < cap,
                    "conditional guard quotient budget exceeded");
            pending.push_back(
                {key, child, symbol, 0, GuardKey{nodes[child].h, {}}});
        };
        push(initial_key, id, input_symbol);
        for (;;) {
            AppendFrame &frame = pending.back();
            if (frame.next_edge == 2) {
                const U key = frame.key;
                const I result = intern(frame.output);
                pending.pop_back();
                memo.emplace(key, result);
                if (pending.empty()) {
                    return result;
                }
                AppendFrame &parent = pending.back();
                parent.output.e[parent.next_edge - 1].child = result;
                continue;
            }
            const int branch = frame.next_edge++;
            const Edge edge = nodes[frame.id].e[carry(frame.symbol, branch)];
            if (terminal(edge.child)) {
                frame.output.e[branch] = {edge.child, 0, 0};
                continue;
            }
            const bool birth = frame.output.h % 2 == 0;
            const auto gate = phase::cell(frame.symbol, edge.a, branch,
                                          birth ? edge.v + 1 : 0);
            frame.output.e[branch] = {
                0,
                gate.forward,
                Byte(birth ? gate.high : 0),
            };
            const U child_key = (U(edge.child) * 19) + U(gate.next);
            const auto found = memo.find(child_key);
            if (found == memo.end()) {
                push(child_key, edge.child, gate.next);
            } else {
                frame.output.e[branch].child = found->second;
            }
        }
    }

    GuardResult::GuardWork work;

    I uniform(I id, int symbol, U count) {
        if (terminal(id)) {
            return id;
        }
        const U keep = std::min<U>(count, (2 * U(nodes[id].h)) + 2);
        const U contracted = count - keep;
        require(contracted <=
                    std::numeric_limits<U>::max() - work.contracted_columns,
                "phase work counter overflow");
        work.contracted_columns += contracted;
        for (U index = 0; index < keep && !terminal(id); ++index) {
            id = append(id, symbol);
        }
        return id;
    }
    I fuse_birth(I id, const diagonal::Summary &summary) {
        if (terminal(id)) {
            return id;
        }
        const GuardKey old = nodes[id];
        require(old.h % 2 == 0 && summary.birth_ready(),
                "invalid birth diagonal certificate");
        ++work.fused_births;
        const Edge edge = old.e[int(summary.first > 9)];
        if (terminal(edge.child)) {
            return edge.child;
        }
        const I child = uniform(
            append(edge.child, phase::digit(summary.first, edge.a) + edge.v),
            summary.one, summary.length - 1);
        GuardKey output{old.h, {}};
        for (int branch = 0; branch < 2; ++branch) {
            output.e[branch] = {
                child,
                Byte(summary.last > 9),
                Byte(phase::digit(summary.last, branch)),
            };
        }
        return intern(output);
    }
    I third(I id, int left_first, int left_second, int first, int last,
            int right, const diagonal::Summary &summary) {
        if (terminal(id)) {
            return id;
        }
        const GuardKey old = nodes[id];
        const int inlet_one = int(first > 9);
        const int inlet_zero = carry(left_second, inlet_one);
        const Edge edge = old.e[carry(left_first, inlet_zero)];
        if (terminal(edge.child)) {
            return edge.child;
        }
        const int carry_zero = carry(left_first, edge.a);
        const int carry_one = carry(left_second, carry_zero);
        I next = append(edge.child, phase::digit(left_first, edge.a) + edge.v);
        next = append(
            next,
            phase::birth(left_first, left_second, carry_zero, inlet_zero).sum);
        next = append(
            next, phase::birth(left_second, first, carry_one, inlet_one).sum);
        next = uniform(next, summary.three, summary.length - 4);
        GuardKey output{old.h, {}};
        for (int branch = 0; branch < 2; ++branch) {
            const auto value =
                phase::birth(last, right, int(last > 9), carry(right, branch));
            output.e[branch] = {
                append(next, value.sum),
                Byte(carry(right, int(last > 9))),
                Byte(phase::digit(right, branch)),
            };
        }
        return intern(output);
    }
    I fuse_three(I id, const diagonal::Summary &summary) {
        if (terminal(id)) {
            return id;
        }
        const GuardKey old = nodes[id];
        require(old.h >= 4 && old.h % 2 == 0 && summary.triple_ready(),
                "invalid three-row diagonal certificate");
        ++work.fused_diagonals;
        const Edge edge = old.e[int(summary.first > 9)];
        if (terminal(edge.child)) {
            return edge.child;
        }
        const int exposed = phase::digit(summary.first, edge.a) + edge.v;
        const auto first =
            diagonal::reset_birth(summary.head[0], summary.head[1]);
        const auto second =
            diagonal::reset_birth(summary.head[1], summary.head[2]);
        const auto penultimate =
            diagonal::reset_birth(summary.tail[1], summary.tail[2]);
        const auto last =
            diagonal::reset_birth(summary.tail[2], summary.tail[3]);
        const GuardKey middle = nodes[edge.child];
        const Edge inner = middle.e[carry(exposed, first.gt)];
        I child = inner.child;
        if (!terminal(child)) {
            const int left_first = phase::quiet(exposed, inner.a, first.gt).sum;
            const int left_second =
                phase::quiet(first.sum, carry(exposed, inner.a), second.gt).sum;
            const int core_first = diagonal::quiet_core(summary.head);
            const int core_last = diagonal::quiet_core(summary.tail);
            GuardKey response{middle.h, {}};
            for (int branch = 0; branch < 2; ++branch) {
                const int right =
                    phase::quiet(last.sum, penultimate.gt, branch).sum;
                response.e[branch] = {
                    third(child, left_first, left_second, core_first, core_last,
                          right, summary),
                    last.gt,
                    0,
                };
            }
            child = intern(response);
        }
        GuardKey output{old.h, {}};
        for (int branch = 0; branch < 2; ++branch) {
            output.e[branch] = {
                child,
                Byte(summary.last > 9),
                Byte(phase::digit(summary.last, branch)),
            };
        }
        return intern(output);
    }

    I flat(I id, const Word &source, std::size_t index, bool fused) {
        while (index < source.size() && !terminal(id)) {
            const int symbol = source[index];
            ++work.source_reads;
            if (!fused || source.size() - index < 8) {
                id = append(id, symbol);
                ++index;
                continue;
            }
            std::size_t scan = index + 1;
            while (scan < source.size() && source[scan] == symbol) {
                ++scan;
                ++work.source_reads;
            }
            if (scan - index >= 8) {
                id = uniform(id, symbol, scan - index);
                index = scan;
                continue;
            }
            if (symbol == 9) {
                id = append(id, symbol);
                ++index;
                continue;
            }
            std::size_t one_end = index + 1;
            int one = diagonal::EMPTY, reset = symbol;
            for (scan = index + 1; scan < source.size();) {
                int next = source[scan];
                ++work.source_reads;
                int gap = 0;
                if (next == 9) {
                    if (++scan == source.size()) {
                        break;
                    }
                    next = source[scan];
                    ++work.source_reads;
                    gap = 1;
                }
                const int label = diagonal::links[(
                    (((std::size_t(gap) * 19) + std::size_t(reset)) * 19) +
                    std::size_t(next))];
                ++work.phase_windows;
                if (label < 0 || (one != diagonal::EMPTY && one != label)) {
                    break;
                }
                one = label;
                reset = next;
                one_end = ++scan;
            }
            std::size_t three_end = index;
            diagonal::RollingThree rotation;
            if (nodes[id].h >= 4) {
                for (scan = index; scan < source.size(); ++scan) {
                    ++work.source_reads;
                    ++work.phase_windows;
                    if (!rotation.push(source[scan])) {
                        break;
                    }
                }
                if (rotation.label >= 0) {
                    three_end = scan;
                }
            }
            const std::size_t end = std::max(one_end, three_end);
            if (end - index >= 8) {
                diagonal::Summary best;
                best.length = end - index;
                best.first = symbol;
                best.last = source[end - 1];
                if (one_end >= three_end) {
                    best.one = one;
                    id = fuse_birth(id, best);
                } else {
                    best.three = rotation.label;
                    best.edge_count = 4;
                    std::copy_n(source.begin() + std::ptrdiff_t(index), 4,
                                best.head.begin());
                    std::copy_n(source.begin() + std::ptrdiff_t(end - 4), 4,
                                best.tail.begin());
                    id = fuse_three(id, best);
                }
                index = end;
            } else {
                id = append(id, symbol);
                ++index;
            }
        }
        return id;
    }

  public:
    Guard(int height, bool want, U limit)
        : endpoint(want), cap(limit), atom(std::size_t(height + 1)) {
        require(cap > 0 && cap < TERMINAL, "invalid guard quotient cap");
    }
    GuardResult profile(const Word &source, int height, bool fused) {
        ++work.source_reads;
        const I result =
            flat(prepare_atom(height, source.front()), source, 1, fused);
        return {mask(result), nodes.size(), memo.size(), work};
    }

    GuardResult grammar(const Word &prefix,
                        const std::vector<GrammarNode> &program,
                        const Word &suffix, int height) {
        constexpr I empty = std::numeric_limits<I>::max();
        struct Block {
            diagonal::Summary summary;
            int constant;
            I left, right;
        };
        std::vector<Block> blocks;
        std::unordered_map<U, I> cats, actions;
        std::array<I, 19> leaves;
        leaves.fill(empty);
        const auto charge = [&] {
            require(nodes.size() + memo.size() + pending.size() < cap,
                    "conditional guard quotient budget exceeded");
            --cap;
        };
        require(program.size() < cap,
                "conditional guard quotient budget exceeded");
        cap -= program.size();
        require(nodes.size() + memo.size() + pending.size() <= cap,
                "conditional guard quotient budget exceeded");
        const auto cat = [&](I left, I right) -> I {
            if (left == empty) {
                return right;
            }
            if (right == empty) {
                return left;
            }
            const U key = (U(left) << 32U) | right;
            const auto found = cats.find(key);
            if (found != cats.end()) {
                return found->second;
            }
            const auto &first = blocks[left];
            const auto &second = blocks[right];
            constexpr U extent_limit = std::numeric_limits<U>::max() / 2;
            require(second.summary.length <= extent_limit &&
                        first.summary.length <=
                            extent_limit - second.summary.length,
                    "repeated phase extent overflow");
            const auto summary = diagonal::join(first.summary, second.summary);
            const int constant =
                first.constant == second.constant ? first.constant : -1;
            charge();
            const I id = I(blocks.size());
            blocks.push_back({summary, constant, left, right});
            cats.emplace(key, id);
            ++work.summary_joins;
            ++work.grammar_nodes;
            return id;
        };
        std::vector<I> roots;
        roots.reserve(program.size());
        for (const auto &node : program) {
            I id = empty;
            if (node.kind == 0) {
                require(node.first < 19 && node.second == 0,
                        "invalid phase grammar terminal");
                id = leaves[std::size_t(node.first)];
                if (id == empty) {
                    charge();
                    id = I(blocks.size());
                    leaves[std::size_t(node.first)] = id;
                    blocks.push_back({
                        diagonal::Summary::atom(Byte(node.first)),
                        int(node.first),
                        empty,
                        empty,
                    });
                    ++work.grammar_nodes;
                    ++work.source_reads;
                }
            } else if (node.kind == 1) {
                require(node.first < roots.size() && node.second < roots.size(),
                        "invalid phase grammar child");
                id = cat(roots[std::size_t(node.first)],
                         roots[std::size_t(node.second)]);
            } else if (node.kind == 2) {
                require(node.first < roots.size(),
                        "invalid phase grammar child");
                I base = roots[std::size_t(node.first)];
                U repetitions = node.second;
                if (base != empty) {
                    constexpr U extent_limit =
                        std::numeric_limits<U>::max() / 2;
                    require(blocks[base].summary.length == 0 ||
                                repetitions <=
                                    extent_limit / blocks[base].summary.length,
                            "repeated phase extent overflow");
                    while (repetitions != 0U) {
                        if ((repetitions & 1U) != 0U) {
                            id = cat(id, base);
                        }
                        repetitions >>= 1U;
                        if (repetitions != 0U) {
                            base = cat(base, base);
                        }
                    }
                }
            } else {
                throw std::runtime_error("invalid phase grammar opcode");
            }
            roots.push_back(id);
        }
        ++work.source_reads;
        I result = flat(prepare_atom(height, prefix.front()), prefix, 1, true);
        struct Task {
            I input, node;
            int stage;
        };
        std::vector<Task> stack;
        if (!roots.empty() && roots.back() != empty) {
            stack.push_back({result, roots.back(), 0});
        }
        while (!stack.empty()) {
            const Task task = stack.back();
            const U key = (U(task.input) << 32U) | task.node;
            const auto &block = blocks[task.node];
            if (task.stage == 0) {
                if (terminal(task.input)) {
                    result = task.input;
                    stack.pop_back();
                    continue;
                }
                const auto found = actions.find(key);
                if (found != actions.end()) {
                    result = found->second;
                    stack.pop_back();
                    continue;
                }
                if (block.constant >= 0) {
                    result = uniform(task.input, block.constant,
                                     block.summary.length);
                } else if (nodes[task.input].h >= 4 &&
                           block.summary.triple_ready()) {
                    result = fuse_three(task.input, block.summary);
                } else if (block.summary.birth_ready()) {
                    result = fuse_birth(task.input, block.summary);
                } else {
                    stack.back().stage = 1;
                    stack.push_back({task.input, block.left, 0});
                    continue;
                }
            } else if (task.stage == 1 && !terminal(result)) {
                stack.back().stage = 2;
                stack.push_back({result, block.right, 0});
                continue;
            }
            charge();
            actions.emplace(key, result);
            ++work.grammar_appends;
            stack.pop_back();
        }
        result = flat(result, suffix, 0, true);
        return {mask(result), nodes.size(), memo.size(), work};
    }

    GuardResult query(const Word &source, int height) {
        I id = prepare_atom(height, source.front());
        for (std::size_t index = 1; index < source.size() && !terminal(id);
             ++index) {
            id = append(id, source[index]);
        }
        return {mask(id), nodes.size(), memo.size(), work};
    }
};
} // namespace causal_add::guard98_detail
#endif
