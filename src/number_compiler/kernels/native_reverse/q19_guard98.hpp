#ifndef NUMBER_COMPILER_NATIVE_Q19_GUARD98_HPP
#define NUMBER_COMPILER_NATIVE_Q19_GUARD98_HPP

#include "causal_add.hpp"
#include "pair_half_kick.hpp"
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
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
    bool operator==(const GuardKey &b) const {
        return h == b.h && e[0].child == b.e[0].child && e[0].a == b.e[0].a &&
               e[0].v == b.e[0].v && e[1].child == b.e[1].child &&
               e[1].a == b.e[1].a && e[1].v == b.e[1].v;
    }
};
struct GuardHash {
    std::size_t operator()(const GuardKey &k) const {
        U v = U(k.h);
        for (const auto &e : k.e) {
            v = (v * 0x9e3779b97f4a7c15ULL) ^
                ((U(e.child) << 8U) | (U(e.a) << 4U) | e.v);
        }
        return std::size_t(v ^ (v >> 32U));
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
        const int digit = phase::digit(sum, branch);
        const int inlet = static_cast<int>(birth);
        const int target =
            phase::digit(sum, inlet) + (birth ? 7 + forward : digit);
        return {target, Byte(carry(sum, inlet)), Byte(birth ? digit : 0)};
    }

    static I symbol_bit(int sum) { return I{1} << unsigned(sum); }

    I prepare_atom(int height, Byte source) {
        // Close the selected root under its two ordered carries before
        // allocating any guard nodes. Each child has strictly lower height.
        std::vector<I> needed(atom.size());
        needed.back() = symbol_bit(source);
        for (int d = height; d > 0; --d) {
            const bool birth = d % 2 == 0;
            for (I bits = needed[std::size_t(d)]; bits != 0;
                 bits &= bits - 1U) {
                const int sum = std::countr_zero(bits);
                for (int branch = 0; branch < 2; ++branch) {
                    const int target = atom_edge(sum, branch, birth).target;
                    if (target >= 0) {
                        needed[std::size_t(d - 1)] |= symbol_bit(target);
                    }
                }
            }
        }
        for (I bits = needed.front(); bits != 0; bits &= bits - 1U) {
            const int sum = std::countr_zero(bits);
            atom[0][std::size_t(sum)] =
                leaf(symbol_bit(endpoint ? sum + 1 : 1));
        }
        for (int d = 1; d <= height; ++d) {
            const bool birth = d % 2 == 0;
            for (I bits = needed[std::size_t(d)]; bits != 0;
                 bits &= bits - 1U) {
                const int sum = std::countr_zero(bits);
                GuardKey key{d, {}};
                for (int branch = 0; branch < 2; ++branch) {
                    const AtomEdge edge = atom_edge(sum, branch, birth);
                    if (edge.target < 0) {
                        key.e[branch] = {leaf(1), 0, 0};
                    } else {
                        key.e[branch] = {
                            atom[std::size_t(d - 1)][std::size_t(edge.target)],
                            edge.carry,
                            edge.digit,
                        };
                    }
                }
                atom[std::size_t(d)][std::size_t(sum)] = intern(key);
            }
        }
        return atom.back()[source];
    }
    I mask(I id) const { return terminal(id) ? (id & ~TERMINAL) : masks[id]; }
    I intern(GuardKey k) {
        if (k.e[0].child == k.e[1].child && terminal(k.e[0].child)) {
            return k.e[0].child;
        }
        for (auto &e : k.e) {
            if (terminal(e.child)) {
                e.a = 0;
                e.v = 0;
            }
        }
        auto it = interned.find(k);
        if (it != interned.end()) {
            return it->second;
        }
        require(nodes.size() + memo.size() + pending.size() < cap,
                "conditional guard quotient budget exceeded");
        I id = I(nodes.size());
        nodes.push_back(k);
        masks.push_back(mask(k.e[0].child) | mask(k.e[1].child));
        interned.emplace(k, id);
        return id;
    }
    I append(I id, int s) {
        if (terminal(id)) {
            return id;
        }
        const U initial_key = (U(id) * 19) + U(s);
        if (auto found = memo.find(initial_key); found != memo.end()) {
            return found->second;
        }

        auto push = [&](U key, I child, int symbol) {
            require(nodes.size() + memo.size() + pending.size() < cap,
                    "conditional guard quotient budget exceeded");
            pending.push_back(
                {key, child, symbol, 0, GuardKey{nodes[child].h, {}}});
        };
        push(initial_key, id, s);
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
            const int digit = phase::digit(frame.symbol, branch);
            const int next =
                phase::digit(frame.symbol, edge.a) + (birth ? edge.v : digit);
            frame.output.e[branch] = {
                0,
                Byte(carry(frame.symbol, edge.a)),
                Byte(birth ? digit : 0),
            };
            const U child_key = (U(edge.child) * 19) + U(next);
            const auto found = memo.find(child_key);
            if (found == memo.end()) {
                push(child_key, edge.child, next);
            } else {
                frame.output.e[branch].child = found->second;
            }
        }
    }

  public:
    Guard(int h, bool want, U limit)
        : endpoint(want), cap(limit), atom(std::size_t(h + 1)) {
        require(cap > 0 && cap < TERMINAL, "invalid guard quotient cap");
    }
    GuardResult query(const Word &source, int h) {
        I id = prepare_atom(h, source.front());
        for (std::size_t i = 1; i < source.size() && !terminal(id); ++i) {
            id = append(id, source[i]);
        }
        return {mask(id), nodes.size(), memo.size()};
    }
};
} // namespace causal_add::guard98_detail
#endif
