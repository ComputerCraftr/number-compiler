#ifndef NUMBER_COMPILER_DENSE_MACRO_BANK_HPP
#define NUMBER_COMPILER_DENSE_MACRO_BANK_HPP

#include "../native_common/bitplane_word.hpp"
#include "cartier_lie_ring.hpp"
#include "dense_digitplanes.hpp"
#include "flat_action_memo.hpp"
#include "rev10_periodic_memo.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <numeric>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace reflected_multiply::dense {
constexpr int kWordMemoLimit = 256;
constexpr int kBytesPerWidth = 8;
constexpr int kBankScratchOverhead = 16384;
constexpr int kActionBytes = 512;
constexpr int kNodeBytes = 128;
constexpr int kActionBase = 32;
constexpr int kActionWidthDivisor = 8;
#ifdef NUMBER_COMPILER_TEST_ACTION_CAP
constexpr int kActionLimit = 128;
#else
constexpr int kActionLimit = 8192;
#endif
constexpr int kNodeBase = 64;
constexpr int kBankNodeLimit = 16384;
constexpr unsigned kTilePlaneBits = 16U;
constexpr unsigned kTileThirdOffset = 48U;
constexpr unsigned kTileSecondOffset = 32U;
constexpr int kBankRadix = 10;
constexpr int kPortSlots = 10;
using RawDigits = std::vector<std::uint8_t>;
struct MacroWork {
    std::uint64_t hits = 0, joins = 0, leaves = 0, skipped = 0, nodes = 0,
                  actions = 0, bands = 0, refusals = 0, bytes = 0, reclaims = 0,
                  hit_words = 0, continuation_bands = 0, committed_blocks = 0,
                  resumed_blocks = 0, numeric_materializations = 0,
                  text_publications = 0;
    std::uint64_t cartier_states = 0, cartier_cells = 0, cartier_regions = 0,
                  cartier_digits = 0, cartier_port_builds = 0,
                  cartier_band_words = 0;
#ifdef NUMBER_COMPILER_REV10_DISPATCH_TEST
    std::uint64_t source_preparations = 0;
#endif
};

inline bool completed_raw_blocks(const MacroWork &work, std::size_t ticks) {
    const auto total = ticks / 4;
    return work.committed_blocks <= total &&
           work.resumed_blocks == total - work.committed_blocks;
}

namespace macro_detail {
#ifdef NUMBER_COMPILER_TEST_MACRO_REFUSAL
inline int cartier_fault = 0;
inline std::size_t cartier_completed = 0;
constexpr std::size_t first_fault_block = 64;
inline std::size_t cartier_fault_start = first_fault_block;
inline void cartier_test_fault(int kind) {
    if (cartier_fault == kind && cartier_completed >= cartier_fault_start) {
        throw Refused{};
    }
}
#endif
// Only nonzero symbols in each live one-hot plane are necessary. The zero
// plane is their complement, unused planes are zero, high lanes are dead.
// Low lanes never depend on high lanes in digitplanes (left shifts and
// addition), so this is an exact congruence of the full outgoing port.
using Port = std::array<Word, kPortSlots>;
template <int M> Port encode(const State &state, int count) {
    const Word mask = bitplane_word::ones(static_cast<unsigned>(count));
    Port out{};
    std::size_t slot = 0;
    auto take = [&](const Planes &planes, int radix) {
        for (int digit = 1; digit < radix; ++digit) {
            out[slot++] = planes[static_cast<std::size_t>(digit)] & mask;
        }
    };
    take(state.r, kBankRadix / M);
    take(state.c, M);
    take(state.s, kBankRadix / M);
    take(state.t, M);
    return out;
}
template <int M> State decode(const Port &port) {
    State state{};
    std::size_t slot = 0;
    auto put = [&](Planes &planes, int radix) {
        Word used = 0;
        for (int digit = 1; digit < radix; ++digit) {
            planes[static_cast<std::size_t>(digit)] = port[slot++];
            used |= planes[static_cast<std::size_t>(digit)];
        }
        planes[0] = ~used;
    };
    put(state.r, kBankRadix / M);
    put(state.c, M);
    put(state.s, kBankRadix / M);
    put(state.t, M);
    return state;
}

struct NodeKey {
    Word a, b;
    unsigned leaf_length = 0;
    bool operator==(const NodeKey &) const = default;
};
struct NodeHash {
    std::size_t operator()(const NodeKey &key_value) const {
        return mix(
            {mix({mix({0, key_value.a}), key_value.b}), key_value.leaf_length});
    }
};
// Four 16-bit digit planes, not a base-ten integer. The width is an
// exact spatial extent; leading and trailing zeroes remain distinct.
inline unsigned tile_digit(Word bits, unsigned bit_index) {
    return unsigned((bits >> bit_index) & 1U) |
           (unsigned((bits >> (kTilePlaneBits + bit_index)) & 1U) << 1U) |
           (unsigned((bits >> (kTileSecondOffset + bit_index)) & 1U) << 2U) |
           (unsigned((bits >> (kTileThirdOffset + bit_index)) & 1U) << 3U);
}
inline void tile_put(Word &bits, unsigned bit_index, unsigned digit_value) {
    for (unsigned plane = 0; plane < 4; ++plane) {
        bits |= Word((digit_value >> plane) & 1U)
                << ((kTilePlaneBits * plane) + bit_index);
    }
}
struct Node {
    NodeKey key;
    std::size_t width;
    bool zero;
};
struct ActionKey {
    Port inlet;
    Id source;
    int lanes;
    bool operator==(const ActionKey &) const = default;
};
struct ActionHash {
    std::size_t operator()(const ActionKey &key) const {
        auto hash = mix({key.source, static_cast<Word>(key.lanes)});
        for (auto word : key.inlet) {
            hash = mix({hash, word});
        }
        return hash;
    }
};
struct Response {
    Port outlet;
    Id output;
};

// Source-issued cyclic guard for one packed band. Its original full-run
// authentication and closed graph live outside the band owner. At the
// receiving cut, each lane is reconstructed from two adjacent sections
// of that graph, not from a previously constructed physical row.
struct BandRegion {
    std::size_t begin, end, origin, pairs, phase;
    const cartier::Cycle *cycle;
    std::string pointed;
    struct CachedPort {
        int lanes;
        Port value;
    };
    std::array<std::optional<CachedPort>, cartier::max_period> ports{};
    RegionWordMemo words{};

    struct OutletInput {
        std::size_t cut;
        int lanes;
        MacroWork &work;
    };
    template <int M> Port outlet(OutletInput input) {
        const auto &[cut, lanes, work] = input;
        constexpr int base = 10 / M;
        const auto source_period = pointed.size();
        const auto cut_phase = (cut - origin) % source_period;
        const auto &prior = ports[cut_phase];
        if (prior && prior->lanes == lanes) {
            return prior->value;
        }
        State state{};
        const auto order = cycle->order();
        const auto period = order / std::gcd(order, std::size_t{2});
        const auto primitive =
            std::min<std::size_t>(period, static_cast<std::size_t>(lanes));
        for (std::size_t lane_index = 0; lane_index < primitive; ++lane_index) {
            const auto pair_index = pairs + (2 * lane_index);
            const auto near_phase =
                phase + ((cut_phase + source_period - 1) % source_period);
            const auto mark = cycle->template joint<M>(pair_index, near_phase);
            const auto next =
                cycle->template joint<M>(pair_index + 1, near_phase);
            const Word bit = Word{1} << lane_index;
            state.r[static_cast<std::size_t>(mark.digit % base)] |= bit;
            state.c[static_cast<std::size_t>(mark.left / M)] |= bit;
            state.s[static_cast<std::size_t>(next.digit % base)] |= bit;
            state.t[static_cast<std::size_t>(next.left / M)] |= bit;
        }
        // Lift the finite two-pair phase word to the machine's live lanes.
        // Only a bounded packed port is constructed, never a temporal row
        // or a phase word whose length depends on the requested horizon.
        for (auto filled = primitive; filled < static_cast<std::size_t>(lanes);
             filled *= 2) {
            for (auto *planes : {&state.r, &state.c, &state.s, &state.t}) {
                for (auto &mask : *planes) {
                    mask |= mask << filled;
                }
            }
        }
        ++work.cartier_port_builds;
        const auto value = encode<M>(state, lanes);
        ports[cut_phase] = CachedPort{lanes, value};
        return value;
    }
};

// A canonical length-dependent binary decomposition, with at most 16
// digits per leaf. Equal words have equal IDs irrespective of position,
// source grammar or whether produced by another band.  The sentinel in a
// literal leaf is length, not a packed temporal history or countdown.
// No transition is retained without exact source and complete boundary.
template <int M> class Bank {
    static constexpr std::size_t leaf_width = 16;
    std::size_t node_cap_, action_cap_;
    bool pmull_;
    MacroWork &work_;
    std::uint64_t &updates_;
    std::vector<Node> nodes_{{{0, 0}, 0, true}};
    FlatMemo<NodeKey, Id, NodeHash> words_;
    FlatMemo<ActionKey, Response, ActionHash> actions_;

    Id intern(NodeKey key, std::size_t width, bool zero) {
        if (const auto *found = words_.find(key)) {
            return *found;
        }
        if (words_.size() == node_cap_) {
            throw Refused{};
        }
        const auto id = static_cast<Id>(nodes_.size());
        nodes_.push_back({key, width, zero});
        words_.emplace(key, id);
        ++work_.nodes;
        return id;
    }
    Id literal_code(Word value, std::size_t width, bool zero) {
        return intern({0, value, static_cast<unsigned>(width)}, width, zero);
    }
    Id literal(std::string_view digits) {
        Word value = 0;
        for (unsigned index = 0; index < digits.size(); ++index) {
            tile_put(value, index, static_cast<unsigned>(digits[index] - '0'));
        }
        return literal_code(value, digits.size(), value == 0);
    }
    Id join(Id left, Id right) {
        return intern({left, right}, nodes_[left].width + nodes_[right].width,
                      nodes_[left].zero && nodes_[right].zero);
    }
    static std::size_t split(std::size_t width) {
        // Fixed leaf alignment, not dependent on the physical coordinate.
        return std::bit_floor((width - 1) / leaf_width) * leaf_width;
    }

  public:
    Bank(std::size_t width, bool pmull, MacroWork &work, std::uint64_t &updates)
        : node_cap_(
              std::min<std::size_t>(kBankNodeLimit, (width / 4) + kNodeBase)),
          action_cap_(memo_limit(std::min<std::size_t>(
              kActionLimit, (width / kActionWidthDivisor) + kActionBase))),
          pmull_(pmull), work_(work), updates_(updates), words_(node_cap_),
          actions_(action_cap_) {
        nodes_.reserve(node_cap_ + 1);
        // Conservative owned scratch bound including vectors, map buckets,
        // allocation overhead and recursive frames. Existing receiving
        // reservation is >= 256*width + 128 KiB. No global cache.
        // Two arenas may coexist during a semantic DAG handoff. The
        // old one is destroyed before the next band is evaluated.
        work_.bytes = std::max<std::uint64_t>(
            work_.bytes,
            (2 * ((kNodeBytes * (node_cap_ + 1)) +
                  (kActionBytes * action_cap_) + kBankScratchOverhead)) +
                (4 * (node_cap_ + 1)) + (kBytesPerWidth * width));
    }
    Id source(std::string_view digits) {
        struct Pending {
            std::size_t offset, width;
            Id left;
        };
        std::array<Pending, std::numeric_limits<std::size_t>::digits> pending;
        std::size_t depth = 0;
        std::size_t offset = 0;
        std::size_t length = digits.size();
        while (true) {
            while (length > leaf_width) {
                const auto left_width = split(length);
                pending[depth++] = {
                    offset + left_width,
                    length - left_width,
                    0,
                };
                length = left_width;
            }
            Id result = literal(digits.substr(offset, length));
            while (depth != 0 && pending[depth - 1].left != 0) {
                result = join(pending[--depth].left, result);
            }
            if (depth == 0) {
                return result;
            }
            auto &right = pending[depth - 1];
            right.left = result;
            offset = right.offset;
            length = right.width;
        }
    }
    std::size_t nodes() const { return words_.size(); }
    bool pressure() const {
        return words_.size() > node_cap_ / 3 ||
               actions_.size() > action_cap_ / 3;
    }
    Id import(const Bank &donor, Id root, std::vector<Id> &map) {
        const auto requested = root;
        std::array<Id, std::numeric_limits<std::size_t>::digits> pending;
        std::size_t depth = 0;
        for (;;) {
            const auto &node = donor.nodes_[root];
            if (map[root] == 0U && node.key.a != 0) {
                const auto left = static_cast<Id>(node.key.a);
                const auto right = static_cast<Id>(node.key.b);
                if (map[left] == 0U || map[right] == 0U) {
                    pending[depth++] = root;
                    root = map[left] == 0U ? left : right;
                    continue;
                }
                map[root] = join(map[left], map[right]);
            } else if (map[root] == 0U) {
                map[root] = intern(node.key, node.width, node.zero);
            }
            if (depth == 0) {
                return map[requested];
            }
            root = pending[--depth];
        }
    }
    std::vector<Id> relocation(const Bank &donor) const {
        return std::vector<Id>(donor.nodes_.size());
    }
    void retain_live(const Bank &donor, const std::vector<Id> &map) {
        donor.actions_.each([&](const ActionKey &prior,
                                const Response &response) {
            if (map[prior.source] == 0U || map[response.output] == 0U ||
                actions_.size() >= action_cap_ / 2) {
                return;
            }
            auto key = prior;
            key.source = map[prior.source];
            actions_.emplace(key,
                             Response{response.outlet, map[response.output]});
        });
    }
    Id import(const Bank &donor, Id root) {
        auto map = relocation(donor);
        const auto result = import(donor, root, map);
        retain_live(donor, map);
        return result;
    }
    Response apply_uncommitted(Id root, const Port &inlet, int lanes) {
        struct Pending {
            ActionKey key;
            Id right_root;
            Id left_output;
        };
        std::array<Pending, std::numeric_limits<std::size_t>::digits> pending;
        std::size_t depth = 0;
        Port current_inlet = inlet;
        while (true) {
            const auto node = nodes_[root];
            const ActionKey key{current_inlet, root, lanes};
            Response response;
            if (node.zero && current_inlet == Port{}) {
                work_.skipped += node.width;
                response = {current_inlet, root};
            } else if (const auto *found = actions_.find(key)) {
                ++work_.hits;
                work_.skipped += node.width;
                work_.hit_words += node.width;
                response = *found;
            } else {
                if (actions_.size() == action_cap_) {
                    throw Refused{};
                }
                if (node.key.a != 0) {
                    ++work_.joins;
                    pending[depth++] = {key, static_cast<Id>(node.key.b), 0};
                    root = static_cast<Id>(node.key.a);
                    continue;
                }
                ++work_.leaves;
                auto state = decode<M>(current_inlet);
                Word output = 0;
                for (unsigned index = 0; index < node.width; ++index) {
                    const auto digit = static_cast<unsigned>(digitplanes<M>({
                        state,
                        static_cast<int>(tile_digit(node.key.b, index)),
                        lanes,
                        true,
                        pmull_,
                    }));
                    tile_put(output, index, digit);
                    ++updates_;
                }
                response = {
                    encode<M>(state, lanes),
                    literal_code(output, node.width, output == 0),
                };
                actions_.emplace(key, response);
                ++work_.actions;
            }
            // A completed left child supplies the right child's inlet.
            // Checked child responses may remain cached if a parent refuses.
            while (depth != 0 && pending[depth - 1].left_output != 0) {
                const auto &parent = pending[--depth];
                response.output = join(parent.left_output, response.output);
                if (actions_.size() == action_cap_) {
                    throw Refused{};
                }
                actions_.emplace(parent.key, response);
                ++work_.actions;
            }
            if (depth == 0) {
                return response;
            }
            auto &parent = pending[depth - 1];
            parent.left_output = response.output;
            current_inlet = response.outlet;
            root = parent.right_root;
        }
    }
    Response apply(Id root, const Port &inlet, int lanes) {
        const auto nodes = nodes_.size();
        const auto words = words_.size();
        const auto actions = actions_.size();
        try {
            return apply_uncommitted(root, inlet, lanes);
        } catch (...) {
            actions_.rollback(actions);
            words_.rollback(words);
            nodes_.resize(nodes);
            throw;
        }
    }
    Id periodic_word_impl(BandRegion &region, std::size_t width,
                          std::size_t phase,
                          std::array<std::pair<std::size_t, std::size_t>,
                                     kWordMemoLimit> &inserted,
                          std::size_t &count) {
        struct Pending {
            std::size_t width, phase, left_width;
            Id left;
        };
        std::array<Pending, std::numeric_limits<std::size_t>::digits> pending;
        std::size_t depth = 0;
        const auto period = region.pointed.size();
        while (true) {
            phase %= period;
            Id result;
            if (const auto *found = region.words.find(width, phase)) {
                if (*found == 0U) {
                    throw Refused{};
                }
                result = *found;
            } else {
                if (region.words.size() >= inserted.size()) {
                    throw Refused{};
                }
                // An in-flight key has no issued word until its children join.
                region.words.emplace(width, phase, 0);
                inserted[count++] = {width, phase};
                if (width > leaf_width) {
                    const auto left_width = split(width);
                    pending[depth++] = {width, phase, left_width, 0};
                    width = left_width;
                    continue;
                }
                Word value = 0;
                for (std::size_t index = 0; index < width; ++index) {
                    const auto digit = static_cast<unsigned>(
                        region.pointed[(phase + index) % period] - '0');
                    tile_put(value, static_cast<unsigned>(index), digit);
                }
                result = literal_code(value, width, value == 0);
                *region.words.find(width, phase) = result;
#ifdef NUMBER_COMPILER_TEST_MACRO_REFUSAL
                cartier_test_fault(3);
#endif
            }
            while (depth != 0 && pending[depth - 1].left != 0) {
                const auto &parent = pending[--depth];
                result = join(parent.left, result);
                *region.words.find(parent.width, parent.phase) = result;
#ifdef NUMBER_COMPILER_TEST_MACRO_REFUSAL
                cartier_test_fault(3);
#endif
            }
            if (depth == 0) {
                return result;
            }
            auto &parent = pending[depth - 1];
            parent.left = result;
            width = parent.width - parent.left_width;
            phase = parent.phase + parent.left_width;
        }
    }
    Id periodic_word(BandRegion &region, std::size_t width, std::size_t phase) {
        phase %= region.pointed.size();
        if (const auto *found = region.words.find(width, phase);
            (found != nullptr) && ((*found) != 0U)) {
            return *found;
        }
        std::array<std::pair<std::size_t, std::size_t>, kWordMemoLimit>
            inserted{};
        std::size_t count = 0;
        try {
            return periodic_word_impl(region, width, phase, inserted, count);
        } catch (...) {
            while (count != 0U) {
                const auto [inserted_width, inserted_phase] = inserted[--count];
                region.words.erase(inserted_width, inserted_phase);
            }
            throw;
        }
    }
    // A certified periodic fringe can change only one spine of the
    // canonical split. Store the siblings and join in physical order.
    Id extend(Id root, std::size_t width, BandRegion &region,
              std::size_t phase) {
        struct Pending {
            Id left;
            std::size_t fringe_width, fringe_phase;
        };
        std::array<Pending, std::numeric_limits<std::size_t>::digits> pending;
        std::size_t depth = 0;
        while (true) {
            const auto old = nodes_[root].width;
            if (width == old) {
                break;
            }
            if (old == 0U) {
                root = periodic_word(region, width, phase);
                break;
            }
            if (width <= leaf_width) {
                auto value = nodes_[root].key.b;
                for (std::size_t index = old; index < width; ++index) {
                    const auto digit = static_cast<unsigned>(
                        region.pointed[(phase + index - old) %
                                       region.pointed.size()] -
                        '0');
                    tile_put(value, static_cast<unsigned>(index), digit);
                }
                root = literal_code(value, width, value == 0);
                break;
            }
            const auto left_width = split(width);
            if (old <= left_width) {
                pending[depth++] = {
                    0,
                    width - left_width,
                    phase + left_width - old,
                };
                width = left_width;
            } else {
                const auto node = nodes_[root];
                pending[depth++] = {static_cast<Id>(node.key.a), 0, 0};
                root = static_cast<Id>(node.key.b);
                width -= left_width;
            }
        }
        while (depth != 0) {
            const auto frame = pending[--depth];
            if (frame.left != 0) {
                root = join(frame.left, root);
            } else {
                const auto right = periodic_word(region, frame.fringe_width,
                                                 frame.fringe_phase);
                root = join(root, right);
            }
        }
        return root;
    }
    std::size_t width(Id root) const { return nodes_[root].width; }
    void append_numeric(Id root, RawDigits &out) const {
        // The canonical power-of-two split bounds the left spine by the
        // number of size bits. Retain only its pending right children.
        std::array<Id, std::numeric_limits<std::size_t>::digits> pending;
        std::size_t depth = 0;
        for (;;) {
            const auto &node = nodes_[root];
            if (node.key.a != 0) {
                pending[depth++] = static_cast<Id>(node.key.b);
                root = static_cast<Id>(node.key.a);
                continue;
            }
            const auto begin = out.size();
            out.resize(begin + node.width);
            for (unsigned index = 0; index < node.width; ++index) {
                out[begin + index] =
                    static_cast<std::uint8_t>(tile_digit(node.key.b, index));
            }
            if (depth == 0) {
                return;
            }
            root = pending[--depth];
        }
    }
};
} // namespace macro_detail
} // namespace reflected_multiply::dense
#endif
