#ifndef NUMBER_COMPILER_DENSE_MACRO_ACTION_HPP
#define NUMBER_COMPILER_DENSE_MACRO_ACTION_HPP

// Exact spatial composition of one
// full packed temporal band. No physical position or elapsed time is a key.
#include "../native_common/bitplane_word.hpp"
#include "cartier_lie_ring.hpp"
#include "dense_digitplanes.hpp"
#include "rev10_periodic_memo.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <numeric>
#include <optional>
#include <stdexcept>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

namespace rev10::dense {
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
inline std::size_t cartier_fault_start = 64;
inline void cartier_test_fault(int kind) {
    if (cartier_fault == kind && cartier_completed >= cartier_fault_start)
        throw Refused{};
}
#endif
// Only nonzero symbols in each live one-hot plane are necessary. The zero
// plane is their complement, unused planes are zero, high lanes are dead.
// Low lanes never depend on high lanes in digitplanes (left shifts and
// addition), so this is an exact congruence of the full outgoing port.
using Port = std::array<Word, 10>;
template <int M> Port encode(const State &state, int count) {
    const Word mask = bitplane_word::ones(static_cast<unsigned>(count));
    Port out{};
    std::size_t slot = 0;
    auto take = [&](const Planes &planes, int radix) {
        for (int digit = 1; digit < radix; ++digit)
            out[slot++] = planes[static_cast<std::size_t>(digit)] & mask;
    };
    take(state.r, 10 / M);
    take(state.c, M);
    take(state.s, 10 / M);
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
    put(state.r, 10 / M);
    put(state.c, M);
    put(state.s, 10 / M);
    put(state.t, M);
    return state;
}

struct NodeKey {
    Word a, b;
    bool operator==(const NodeKey &) const = default;
};
struct NodeHash {
    std::size_t operator()(const NodeKey &key) const {
        return mix(mix(0, key.a), key.b);
    }
};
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
        auto hash = mix(key.source, static_cast<Word>(key.lanes));
        for (auto word : key.inlet)
            hash = mix(hash, word);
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
    RegionWordMemo words;

    template <int M> Port outlet(std::size_t cut, int lanes, MacroWork &work) {
        constexpr int base = 10 / M;
        const auto source_period = pointed.size();
        const auto cut_phase = (cut - origin) % source_period;
        if (ports[cut_phase] && ports[cut_phase]->lanes == lanes)
            return ports[cut_phase]->value;
        State state{};
        const auto order = cycle->order();
        const auto period = order / std::gcd(order, std::size_t{2});
        const auto primitive =
            std::min<std::size_t>(period, static_cast<std::size_t>(lanes));
        for (std::size_t lane_index = 0; lane_index < primitive; ++lane_index) {
            const auto pair_index = pairs + 2 * lane_index;
            const auto near_phase =
                phase + (cut_phase + source_period - 1) % source_period;
            const auto far_phase =
                phase + (cut_phase + 2 * source_period - 2) % source_period;
            // A single two-tick carry pair has r=d[-1] mod Q and
            // c=H_m(m*(d[-2] mod Q)+H_m(d[-1])). The second pair
            // reads the closed successor section, not a new lane row.
            const int near_digit = cycle->digit(pair_index, near_phase),
                      prev = cycle->digit(pair_index, far_phase);
            const int next_near_digit =
                          cycle->digit(pair_index + 1, near_phase),
                      before = cycle->digit(pair_index + 1, far_phase);
            const Word bit = Word{1} << lane_index;
            state.r[static_cast<std::size_t>(near_digit % base)] |= bit;
            state.c[static_cast<std::size_t>(
                (M * (prev % base) + near_digit / base) / base)] |= bit;
            state.s[static_cast<std::size_t>(next_near_digit % base)] |= bit;
            state.t[static_cast<std::size_t>(
                (M * (before % base) + next_near_digit / base) / base)] |= bit;
        }
        // Lift the finite two-pair phase word to the machine's live lanes.
        // Only a bounded packed port is constructed, never a temporal row
        // or a phase word whose length depends on the requested horizon.
        for (auto filled = primitive; filled < static_cast<std::size_t>(lanes);
             filled *= 2) {
            for (auto *planes : {&state.r, &state.c, &state.s, &state.t})
                for (auto &mask : *planes)
                    mask |= mask << filled;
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
    std::unordered_map<NodeKey, Id, NodeHash> words_;
    std::unordered_map<ActionKey, Response, ActionHash> actions_;

    Id intern(NodeKey key, std::size_t width, bool zero) {
        if (const auto found = words_.find(key); found != words_.end())
            return found->second;
        if (words_.size() == node_cap_)
            throw Refused{};
        const auto id = static_cast<Id>(nodes_.size());
        nodes_.push_back({key, width, zero});
        words_.emplace(key, id);
        ++work_.nodes;
        return id;
    }
    Id literal_code(Word value, std::size_t width, bool zero) {
        return intern({0, value}, width, zero);
    }
    Id literal(std::string_view digits) {
        Word value = 1;
        bool zero = true;
        for (char digit : digits) {
            value = 10 * value + static_cast<unsigned>(digit - '0');
            zero &= digit == '0';
        }
        return literal_code(value, digits.size(), zero);
    }
    Id join(Id left, Id right) {
        return intern({left, right}, nodes_[left].width + nodes_[right].width,
                      nodes_[left].zero && nodes_[right].zero);
    }
    static std::size_t split(std::size_t width) {
        // Fixed leaf alignment, not dependent on the physical coordinate.
        return std::bit_floor((width - 1) / leaf_width) * leaf_width;
    }
    std::string leaf(const Node &node) const {
        std::string digits(node.width, '0');
        auto code = node.key.b;
        for (std::size_t index = node.width; index > 0; --index) {
            digits[index - 1] = static_cast<char>('0' + code % 10);
            code /= 10;
        }
        return digits;
    }

  public:
    Bank(std::size_t width, bool pmull, MacroWork &work, std::uint64_t &updates)
        : node_cap_(std::min<std::size_t>(16384, width / 4 + 64)),
          action_cap_(std::min<std::size_t>(8192, width / 8 + 32)),
          pmull_(pmull), work_(work), updates_(updates) {
#ifdef NUMBER_COMPILER_TEST_ACTION_CAP
        action_cap_ = std::min<std::size_t>(action_cap_, 128);
#endif
        // Conservative owned scratch bound including vectors, map buckets,
        // allocation overhead and recursive frames. Existing receiving
        // reservation is >= 256*width + 128 KiB. No global cache.
        // Two arenas may coexist during a semantic DAG handoff. The
        // old one is destroyed before the next band is evaluated.
        work_.bytes = std::max<std::uint64_t>(
            work_.bytes,
            2 * (128 * (node_cap_ + 1) + 512 * action_cap_ + 16384));
    }
    Id source(std::string_view digits) {
        if (digits.size() <= leaf_width)
            return literal(digits);
        auto left_width = split(digits.size());
        auto left = source(digits.substr(0, left_width));
        auto right = source(digits.substr(left_width));
        return join(left, right);
    }
    std::size_t nodes() const { return words_.size(); }
    bool pressure() const {
        return words_.size() > node_cap_ / 3 ||
               actions_.size() > action_cap_ / 3;
    }
    Id import(const Bank &donor, Id root, std::vector<Id> &map) {
        if (map[root])
            return map[root];
        const auto &node = donor.nodes_[root];
        Id id;
        if (node.key.a == 0)
            id = intern(node.key, node.width, node.zero);
        else {
            auto left = import(donor, static_cast<Id>(node.key.a), map);
            auto right = import(donor, static_cast<Id>(node.key.b), map);
            id = join(left, right);
        }
        return map[root] = id;
    }
    Id import(const Bank &donor, Id root) {
        std::vector<Id> map(donor.nodes_.size());
        return import(donor, root, map);
    }
    Response apply(Id root, const Port &inlet, int lanes) {
        const auto node = nodes_[root]; // recursive publication can grow vector
        if (node.zero && inlet == Port{}) {
            // All-zero band is a fixed point for a zero inlet (all lanes).
            // This shortcut is authenticated by the complete word, not a
            // sample.
            work_.skipped += node.width;
            return {inlet, root};
        }
        const ActionKey key{inlet, root, lanes};
        if (const auto found = actions_.find(key); found != actions_.end()) {
            ++work_.hits;
            work_.skipped += node.width;
            work_.hit_words += node.width;
            return found->second; // no native calls, no children visited
        }
        if (actions_.size() == action_cap_)
            throw Refused{};
        Response response;
        if (node.key.a == 0) {
            ++work_.leaves;
            auto state = decode<M>(inlet);
            std::array<unsigned, leaf_width> digits{};
            auto source = node.key.b;
            for (std::size_t index = node.width; index > 0; --index) {
                digits[index - 1] = static_cast<unsigned>(source % 10);
                source /= 10;
            }
            Word output = 1;
            bool zero = true;
            for (std::size_t index = 0; index < node.width; ++index) {
                const auto digit = static_cast<unsigned>(
                    digitplanes<M>(state, static_cast<int>(digits[index]),
                                   lanes, true, pmull_));
                output = 10 * output + digit;
                zero &= digit == 0;
                ++updates_;
            }
            response = {encode<M>(state, lanes),
                        literal_code(output, node.width, zero)};
        } else {
            ++work_.joins;
            auto left_response =
                apply(static_cast<Id>(node.key.a), inlet, lanes);
            auto right_response =
                apply(static_cast<Id>(node.key.b), left_response.outlet, lanes);
            response = {right_response.outlet,
                        join(left_response.output, right_response.output)};
        }
        if (actions_.size() == action_cap_)
            throw Refused{};
        actions_.emplace(key, response);
        ++work_.actions;
        return response;
    }
    Id periodic_word_impl(
        BandRegion &region, std::size_t width, std::size_t phase,
        std::array<std::pair<std::size_t, std::size_t>, 256> &inserted,
        std::size_t &count) {
        phase %= region.pointed.size();
        const auto key = std::pair{width, phase};
        if (const auto *found = region.words.find(width, phase)) {
            if (!*found)
                throw Refused{};
            return *found;
        }
        if (region.words.size() >= 256)
            throw Refused{};
        // Reserve before recursing; zero is never an issued word ID.
        region.words.emplace(width, phase, 0);
        inserted[count++] = key;
        Id id;
        if (width <= leaf_width) {
            Word value = 1;
            bool zero = true;
            for (std::size_t index = 0; index < width; ++index) {
                const auto digit = static_cast<unsigned>(
                    region.pointed[(phase + index) % region.pointed.size()] -
                    '0');
                value = 10 * value + digit;
                zero &= digit == 0;
            }
            id = literal_code(value, width, zero);
        } else {
            const auto left_width = split(width);
            const auto left =
                periodic_word_impl(region, left_width, phase, inserted, count);
            const auto right =
                periodic_word_impl(region, width - left_width,
                                   phase + left_width, inserted, count);
            id = join(left, right);
        }
        *region.words.find(width, phase) = id;
#ifdef NUMBER_COMPILER_TEST_MACRO_REFUSAL
        cartier_test_fault(3);
#endif
        return id;
    }
    Id periodic_word(BandRegion &region, std::size_t width, std::size_t phase) {
        phase %= region.pointed.size();
        if (const auto *found = region.words.find(width, phase);
            found && *found)
            return *found;
        std::array<std::pair<std::size_t, std::size_t>, 256> inserted{};
        std::size_t count = 0;
        try {
            return periodic_word_impl(region, width, phase, inserted, count);
        } catch (...) {
            while (count) {
                const auto [inserted_width, inserted_phase] = inserted[--count];
                region.words.erase(inserted_width, inserted_phase);
            }
            throw;
        }
    }
    // Append a certified periodic fringe without expanding the retained
    // seam root. The canonical split of an extended word can change only
    // on its right spine (or add a new parent above the old root).
    Id extend(Id root, std::size_t width, BandRegion &region,
              std::size_t phase) {
        const auto old = nodes_[root].width;
        if (width == old)
            return root;
        if (!old)
            return periodic_word(region, width, phase);
        if (width <= leaf_width) {
            auto value = nodes_[root].key.b;
            bool zero = nodes_[root].zero;
            for (std::size_t index = old; index < width; ++index) {
                const auto digit = static_cast<unsigned>(
                    region.pointed[(phase + index - old) %
                                   region.pointed.size()] -
                    '0');
                value = 10 * value + digit;
                zero &= digit == 0;
            }
            return literal_code(value, width, zero);
        }
        const auto left_width = split(width);
        if (old <= left_width) {
            const auto left = extend(root, left_width, region, phase);
            const auto right = periodic_word(region, width - left_width,
                                             phase + left_width - old);
            return join(left, right);
        }
        const auto node = nodes_[root];
        // old>k implies its canonical split is also k.
        const auto left = static_cast<Id>(node.key.a);
        const auto right = extend(static_cast<Id>(node.key.b),
                                  width - left_width, region, phase);
        return join(left, right);
    }
    std::size_t width(Id root) const { return nodes_[root].width; }
    void append_numeric(Id root, RawDigits &out) const {
        const auto &node = nodes_[root];
        if (node.key.a == 0) {
            const auto begin = out.size();
            out.resize(begin + node.width);
            auto code = node.key.b;
            for (std::size_t index = node.width; index > 0; --index) {
                out[begin + index - 1] = static_cast<std::uint8_t>(code % 10);
                code /= 10;
            }
        } else {
            append_numeric(static_cast<Id>(node.key.a), out);
            append_numeric(static_cast<Id>(node.key.b), out);
        }
    }
    void append(Id root, std::string &out) const {
        const auto &node = nodes_[root];
        if (node.key.a == 0)
            out += leaf(node);
        else {
            append(static_cast<Id>(node.key.a), out);
            append(static_cast<Id>(node.key.b), out);
        }
    }
};
} // namespace macro_detail

// Cheap dispatch hint only. No proof is inferred from sampled blocks.
// Admit local repeated words even if the remainder is irregular. The exact
// source interner and complete inlet equality are the proof on every hit.
inline bool promising_macro_source(std::string_view seed, std::size_t ticks) {
    if (ticks < 512)
        return false;
    // Short sources have an authenticated long zero halo. Its full-band
    // fixed action remains profitable even when the nonzero orbit is not
    // periodic. Admit independently of repeated nonzero source words.
    if (seed.size() < 128)
        return ticks >= 1024;
    // At most 64 probes; repeated 16-digit blocks (including shifted motifs).
    std::array<std::string_view, 64> seen{};
    std::size_t used = 0;
    const auto blocks = seed.size() / 16;
    const auto probes = std::min<std::size_t>(blocks, 64);
    std::size_t repeats = 0;
    for (std::size_t index = 0; index < probes; ++index) {
        const auto word =
            seed.substr(16 * (index * (blocks - 1) / (probes - 1)), 16);
        bool duplicate = false;
        for (std::size_t seen_index = 0; seen_index < used; ++seen_index)
            if (seen[seen_index] == word) {
                duplicate = true;
                break;
            }
        if (duplicate)
            ++repeats;
        else
            seen[used++] = word;
    }
    return repeats >= (probes + 3) / 4;
}

// Each initially untouched four-tick lane is zero and, on its first
// inlet, emits zero (verify directly from digitplanes). Hence extending
// the triangular scheduler to a rectangle with zero high lanes does not
// change any active ports or digits. The fixed-height bands can be composed
// in temporal order, each consuming the preceding band output DAG.
// A refusal may resume only from the last complete root on the same fixed
// rectangle. All attempted native work, including rejected work, counts.
#ifdef NUMBER_COMPILER_TEST_MACRO_REFUSAL
inline std::optional<std::size_t> macro_refuse_after_bands;
inline bool macro_test_invalid_width = false;
#endif
template <int M>
void resume_raw_rectangle(RawDigits &out, std::size_t completed,
                          std::size_t blocks, bool pmull,
                          std::uint64_t &updates, MacroWork &work) {
    for (auto block = completed; block < blocks; block += 64) {
        const auto lanes =
            static_cast<int>(std::min<std::size_t>(64, blocks - block));
        auto state = macro_detail::decode<M>(macro_detail::Port{});
        for (auto &digit : out) {
            digit = static_cast<std::uint8_t>(
                digitplanes<M>(state, digit, lanes, true, pmull));
            ++updates;
        }
        ++work.bands;
        ++work.continuation_bands;
        work.resumed_blocks += static_cast<std::size_t>(lanes);
    }
}

template <int M>
std::optional<RawDigits>
macro_rectangle_numeric(std::string_view source, std::size_t blocks,
                        std::uint64_t &updates, MacroWork &work) {
    work.committed_blocks = 0;
    work.resumed_blocks = 0;
    const auto width = source.size();
    using Bank = macro_detail::Bank<M>;
    const bool pmull = has_pmull();
    auto bank = std::make_unique<Bank>(width, pmull, work, updates);
    macro_detail::Id root = 0;
    std::size_t completed = 0;
    try {
        root = bank->source(source);
        for (std::size_t block = 0; block < blocks; block += 64) {
            const auto lanes =
                static_cast<int>(std::min<std::size_t>(64, blocks - block));
            // Reclaim unreachable output nodes at band boundaries. Retain
            // exact source/port identities while the owned bank permits.
            auto reclaim = [&] {
                auto fresh =
                    std::make_unique<Bank>(width, pmull, work, updates);
                root = fresh->import(*bank, root);
                bank = std::move(fresh);
                ++work.reclaims;
            };
            if (block && bank->pressure())
                reclaim();
            try {
                const auto next =
                    bank->apply(root, macro_detail::Port{}, lanes);
#ifdef NUMBER_COMPILER_TEST_MACRO_REFUSAL
                if (macro_refuse_after_bands &&
                    completed >= *macro_refuse_after_bands)
                    throw macro_detail::Refused{};
#endif
                root = next.output;
            } catch (const macro_detail::Refused &) {
                reclaim();
                const auto next =
                    bank->apply(root, macro_detail::Port{}, lanes);
#ifdef NUMBER_COMPILER_TEST_MACRO_REFUSAL
                if (macro_refuse_after_bands &&
                    completed >= *macro_refuse_after_bands)
                    throw macro_detail::Refused{};
#endif
                root = next.output;
            }
            completed += static_cast<std::size_t>(lanes);
            work.committed_blocks = completed;
            ++work.bands;
        }
        RawDigits out;
        out.reserve(width);
        bank->append_numeric(root, out);
        ++work.numeric_materializations;
        work.bytes += out.capacity();
#ifdef NUMBER_COMPILER_TEST_MACRO_REFUSAL
        if (macro_test_invalid_width && completed && !out.empty())
            out.pop_back();
#endif
        if (out.size() != width) {
            if (!completed)
                return std::nullopt;
            throw std::logic_error(
                "completed macro rectangle has invalid width");
        }
        return out;
    } catch (const macro_detail::Refused &) {
        if (!completed)
            return std::nullopt;
        // One bounded bank refusal was handled by the exact continuation.
        ++work.refusals;
        // The bank and materialized word coexist during publication.
        RawDigits out;
        out.reserve(width);
        bank->append_numeric(root, out);
        ++work.numeric_materializations;
        work.bytes += out.capacity();
        if (out.size() != width)
            throw std::logic_error(
                "completed macro rectangle has invalid width");
        bank.reset();
        resume_raw_rectangle<M>(out, completed, blocks, pmull, updates, work);
        return out;
    }
}

inline std::string publish_text(const RawDigits &digits, MacroWork &work) {
    std::string out;
    out.reserve(digits.size());
    for (const auto digit : digits)
        out.push_back(static_cast<char>('0' + digit));
    work.bytes += out.capacity() + 1;
    ++work.text_publications;
    return out;
}

template <int M>
std::optional<std::string>
macro_rectangle(std::string_view source, std::size_t blocks,
                std::uint64_t &updates, MacroWork &work) {
    auto out = macro_rectangle_numeric<M>(source, blocks, updates, work);
    if (!out)
        return std::nullopt;
    return publish_text(*out, work);
}

template <int M>
std::optional<RawDigits>
try_macro_wave_numeric(const std::string &seed, std::size_t ticks,
                       std::uint64_t &updates, MacroWork &work,
                       std::optional<bool> source_promising = std::nullopt) {
    const auto blocks = ticks / 4;
    const auto width = seed.size() + 4 * blocks;
    if (!blocks || !(source_promising ? *source_promising
                                      : promising_macro_source(seed, ticks)))
        return std::nullopt;
    std::string padded_source(seed.rbegin(), seed.rend());
    padded_source.resize(width, '0');
    auto out = macro_rectangle_numeric<M>(padded_source, blocks, updates, work);
    if (!out)
        ++work.refusals;
    return out;
}

template <int M>
std::optional<std::string>
try_macro_wave(const std::string &seed, std::size_t ticks,
               std::uint64_t &updates, MacroWork &work,
               std::optional<bool> source_promising = std::nullopt) {
    auto out =
        try_macro_wave_numeric<M>(seed, ticks, updates, work, source_promising);
    if (!out)
        return std::nullopt;
    return publish_text(*out, work);
}

namespace cartier_detail {
struct Region {
    std::size_t begin, end, graph, phase;
};
struct Entry {
    std::string key;
    std::optional<cartier::Cycle> cycle;
};
struct Plan {
    std::vector<Region> regions;
    std::vector<Entry> graphs;
};
constexpr std::size_t max_regions = 8;
inline std::size_t period(std::string_view source, std::size_t position) {
    constexpr std::size_t probe = 64;
    if (source.size() - position < probe)
        return 0;
    for (std::size_t candidate_period = 1;
         candidate_period <= cartier::max_period; ++candidate_period)
        if (source.substr(position, probe - candidate_period) ==
            source.substr(position + candidate_period,
                          probe - candidate_period))
            return candidate_period;
    return 0;
}

// Authentication of finite spatial runs precedes any occurrence-specific
// work. The guard is exactly containment of [i-ticks,i] in [a,b). Its
// support exit at a fixed i is floor((i-a)/2)+1 pairs; this is not an
// assertion of the first actual wrong digit after an exterior can arrive.
template <int M>
Plan plan(std::string_view source, std::size_t ticks, MacroWork &work) {
    Plan result;
    std::size_t previous = 0;
    for (std::size_t position = 0; position + 64 <= source.size();) {
        const auto candidate_period = period(source, position);
        if (!candidate_period) {
            position += 64;
            continue;
        }
        auto end = position + 64;
        while (end < source.size() &&
               source[end] == source[end - candidate_period])
            ++end;
        auto start = position;
        while (start > previous &&
               source[start - 1] == source[start - 1 + candidate_period])
            --start;
        position = end;
        previous = end;
        if (end - start < ticks + 256)
            continue;
        auto point = cartier::canonical(source.substr(start, candidate_period));
        auto it = std::find_if(
            result.graphs.begin(), result.graphs.end(),
            [&](const Entry &entry) { return entry.key == point.word; });
        if (it == result.graphs.end()) {
            if (result.graphs.size() == max_regions)
                return {};
            auto graph = cartier::close<M>(point.word, work.cartier_states,
                                           work.cartier_cells);
            result.graphs.push_back({point.word, std::move(graph)});
            it = result.graphs.end() - 1;
        }
        if (!it->cycle)
            continue;
        if (result.regions.size() == max_regions)
            return {};
        result.regions.push_back(
            {start, end, static_cast<std::size_t>(it - result.graphs.begin()),
             point.phase});
    }
    return result;
}

inline std::vector<macro_detail::BandRegion>
band(const Plan &plan, std::size_t before, std::size_t after) {
    std::vector<macro_detail::BandRegion> out;
    out.reserve(plan.regions.size());
    for (const auto &region : plan.regions) {
        const auto &graph = *plan.graphs[region.graph].cycle;
        const auto target = graph.power(after / 2, region.phase);
        out.push_back({region.begin + after,
                       region.end,
                       region.begin,
                       before / 2,
                       region.phase,
                       &graph,
                       cartier::rotate(target.word, target.phase),
                       {},
                       {}});
    }
    return out;
}
template <int M>
RawDigits
assemble(const Plan &plan, std::size_t clock, const macro_detail::Bank<M> &bank,
         const std::vector<macro_detail::Id> &roots, std::size_t width) {
    RawDigits out;
    out.reserve(width);
    const auto final = band(plan, clock, clock);
    for (std::size_t root_index = 0; root_index < roots.size(); ++root_index) {
        if (roots[root_index])
            bank.append_numeric(roots[root_index], out);
        if (root_index < final.size()) {
            const auto &region = final[root_index];
            const auto length = region.end - region.begin;
            const auto phase =
                (region.begin - region.origin) % region.pointed.size();
            for (std::size_t digit_index = 0; digit_index < length;
                 ++digit_index)
                out.push_back(static_cast<std::uint8_t>(
                    region.pointed[(phase + digit_index) %
                                   region.pointed.size()] -
                    '0'));
        }
    }
    return out;
}
} // namespace cartier_detail

// Cross-band quotient admission. The closed graph is acquired ONCE from
// the finite source. Only unresolved seam roots enter the existing bank.
// Their moving input cuts and outgoing live ports are derived directly
// from graph powers. No intermediate protected interior is constructed.
template <int M>
std::optional<RawDigits>
try_cartier_wave_numeric(const std::string &seed, std::size_t ticks,
                         std::uint64_t &updates, MacroWork &work,
                         std::optional<bool> source_promising = std::nullopt) {
    work.committed_blocks = 0;
    work.resumed_blocks = 0;
    ticks = (ticks / 4) * 4;
    // The older exact macro bank remains faster for long, narrow x5
    // requests; no eager dense cutover is forced on those sources. This
    // is a measured scheduling gate, separate from the exact proof guard.
    const std::size_t width_ratio = (M == 5 && ticks >= 4096) ? 8 : 4;
    if (ticks < 1024 || seed.size() < width_ratio * ticks ||
        !(source_promising ? *source_promising
                           : promising_macro_source(seed, ticks)))
        return std::nullopt;
    const auto width = seed.size() + ticks;
    std::string padded_source(seed.rbegin(), seed.rend());
    auto plan = cartier_detail::plan<M>(padded_source, ticks, work);
    // At most eight 64-state graphs and eight fixed 512-slot word tables,
    // including phase ports and a temporary region during vector insertion.
    // The pre-existing structural allowance covers even empty tables.
    static_assert((cartier_detail::max_regions + 1) *
                          sizeof(macro_detail::BandRegion) +
                      cartier_detail::max_regions * cartier::max_states *
                          (sizeof(cartier::Point) + 64) <=
                  196608);
    // Include simultaneous committed/imported root vectors explicitly.
    const std::uint64_t overhead =
        196608 + 8 * width +
        2 * (cartier_detail::max_regions + 1) * sizeof(macro_detail::Id);
    work.bytes = std::max(work.bytes, overhead);
    std::size_t covered = 0;
    for (const auto &region : plan.regions)
        covered += region.end - region.begin - ticks;
    if (covered < width / 3)
        return std::nullopt;
    padded_source.resize(width, '0');
    using Bank = macro_detail::Bank<M>;
    const bool pmull = has_pmull();
    auto bank = std::make_unique<Bank>(width, pmull, work, updates);
    std::vector<macro_detail::Id> roots;
    std::size_t completed = 0;
#ifdef NUMBER_COMPILER_TEST_MACRO_REFUSAL
    macro_detail::cartier_completed = 0;
#endif
    try {
        // Only unresolved seam roots are retained. At t=0 their right
        // cuts are the original periodic-run starts, and every other
        // left cut is the preceding run's fixed right endpoint.
        std::size_t cursor = 0;
        for (const auto &region : plan.regions) {
            roots.push_back(
                region.begin == cursor
                    ? 0
                    : bank->source(std::string_view(padded_source)
                                       .substr(cursor, region.begin - cursor)));
            cursor = region.end;
        }
        roots.push_back(
            cursor == width
                ? 0
                : bank->source(std::string_view(padded_source).substr(cursor)));
        for (std::size_t block = 0; block < ticks / 4; block += 64) {
            const auto lanes =
                static_cast<int>(std::min<std::size_t>(64, ticks / 4 - block));
            const auto before = 4 * block,
                       after = before + 4 * static_cast<std::size_t>(lanes);
            auto reclaim = [&] {
                auto fresh =
                    std::make_unique<Bank>(width, pmull, work, updates);
                auto imported = roots;
                for (auto &root : imported)
                    if (root) {
                        root = fresh->import(*bank, root);
#ifdef NUMBER_COMPILER_TEST_MACRO_REFUSAL
                        macro_detail::cartier_test_fault(1);
#endif
                    }
                roots = std::move(imported);
                bank = std::move(fresh);
                ++work.reclaims;
            };
            auto evaluate = [&] {
                auto regions = cartier_detail::band(plan, before, before);
                std::vector<macro_detail::Id> next;
                next.reserve(roots.size());
                for (std::size_t root_index = 0; root_index < roots.size();
                     ++root_index) {
                    auto root = roots[root_index];
                    if (root_index < regions.size()) {
                        // The seam grows only by its newly exposed source
                        // fringe. Obtain this exact slice by orbit phase;
                        // do not build the rest of the protected interior.
                        root = bank->extend(root,
                                            bank->width(root) + after - before,
                                            regions[root_index], before);
                    }
                    const auto inlet =
                        root_index
                            ? regions[root_index - 1].template outlet<M>(
                                  plan.regions[root_index - 1].end, lanes, work)
                            : macro_detail::Port{};
                    next.push_back(root ? bank->apply(root, inlet, lanes).output
                                        : 0);
#ifdef NUMBER_COMPILER_TEST_MACRO_REFUSAL
                    macro_detail::cartier_test_fault(2);
#endif
                }
#ifdef NUMBER_COMPILER_TEST_MACRO_REFUSAL
                // Enter the reclaim path to test failure midway through import.
                if (macro_detail::cartier_fault == 1)
                    macro_detail::cartier_test_fault(1);
#endif
                roots = std::move(next);
            };
            if (block && bank->pressure())
                reclaim();
            try {
                evaluate();
            } catch (const macro_detail::Refused &) {
                reclaim();
                evaluate();
            }
            completed += static_cast<std::size_t>(lanes);
            work.committed_blocks = completed;
#ifdef NUMBER_COMPILER_TEST_MACRO_REFUSAL
            macro_detail::cartier_completed = completed;
#endif
            ++work.bands;
            for (const auto &region : plan.regions)
                work.cartier_band_words += region.end - region.begin - after;
        }
        auto out = cartier_detail::assemble(plan, ticks, *bank, roots, width);
        ++work.numeric_materializations;
        work.bytes += out.capacity();
#ifdef NUMBER_COMPILER_TEST_MACRO_REFUSAL
        if (macro_test_invalid_width && completed && !out.empty())
            out.pop_back();
#endif
        if (out.size() != width) {
            work.bytes += overhead;
            if (!completed)
                return std::nullopt;
            throw std::logic_error(
                "completed cartier rectangle has invalid width");
        }
        work.cartier_regions = plan.regions.size();
        work.cartier_digits = covered;
        work.bytes += overhead;
        return out;
    } catch (const macro_detail::Refused &) {
        work.bytes += overhead;
        if (!completed)
            return std::nullopt;
        ++work.refusals;
        auto out =
            cartier_detail::assemble(plan, 4 * completed, *bank, roots, width);
        ++work.numeric_materializations;
        work.bytes += out.capacity();
        if (out.size() != width)
            throw std::logic_error(
                "completed cartier rectangle has invalid width");
        bank.reset();
        resume_raw_rectangle<M>(out, completed, ticks / 4, pmull, updates,
                                work);
        work.cartier_regions = plan.regions.size();
        work.cartier_digits = covered;
        return out;
    }
}
template <int M>
std::optional<std::string>
try_cartier_wave(const std::string &seed, std::size_t ticks,
                 std::uint64_t &updates, MacroWork &work,
                 std::optional<bool> source_promising = std::nullopt) {
    auto out = try_cartier_wave_numeric<M>(seed, ticks, updates, work,
                                           source_promising);
    if (!out)
        return std::nullopt;
    return publish_text(*out, work);
}
} // namespace rev10::dense
#endif
