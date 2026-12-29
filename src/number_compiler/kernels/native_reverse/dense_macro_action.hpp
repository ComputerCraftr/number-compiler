#ifndef NUMBER_COMPILER_DENSE_MACRO_ACTION_HPP
#define NUMBER_COMPILER_DENSE_MACRO_ACTION_HPP

// Exact spatial composition of one
// full packed temporal band. No physical position or elapsed time is a key.
#include "cartier_lie_ring.hpp"
#include "dense_digitplanes.hpp"
#include "dense_macro_bank.hpp"
#include "rev10_periodic_memo.hpp"
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace reflected_multiply::dense {
constexpr int kActionWordBits = 64;
constexpr int kActionWorkLimit = 262144;
constexpr int kActionMinimumBands = 128;
constexpr int kActionMinimumWidth = 1024;
constexpr int kActionWordSlots = 256;
constexpr int kActionTrainThreshold = 512;

// A dispatch owns this physical reflection for exactly one source. The
// receivers still perform their own source, boundary and capacity checks.
class ReflectedSource {
    const std::string *source_;
    std::string digits_;
    bool prepared_ = false;

  public:
    explicit ReflectedSource(const std::string &source) : source_(&source) {}

    std::string &prepare(const std::string &source, MacroWork &work) {
        if (&source != source_) {
            throw std::invalid_argument(
                "reflected source does not match dispatch");
        }
        if (!prepared_) {
            digits_.assign(source.rbegin(), source.rend());
            prepared_ = true;
#ifdef NUMBER_COMPILER_REV10_DISPATCH_TEST
            ++work.source_preparations;
#else
            (void)work;
#endif
        }
        return digits_;
    }
};

// Cheap dispatch hint only. No proof is inferred from sampled blocks.
// Admit local repeated words even if the remainder is irregular. The exact
// source interner and complete inlet equality are the proof on every hit.
inline bool promising_macro_source(std::string_view seed, std::size_t ticks) {
    if (ticks < kActionTrainThreshold) {
        return false;
    }
    // Short sources have an authenticated long zero halo. Its full-band
    // fixed action remains profitable even when the nonzero orbit is not
    // periodic. Admit independently of repeated nonzero source words.
    if (seed.size() < kActionMinimumBands) {
        return ticks >= kActionMinimumWidth;
    }
    // At most 64 probes; repeated 16-digit blocks (including shifted motifs).
    std::array<std::string_view, kActionWordBits> seen{};
    std::size_t used = 0;
    const auto blocks = seed.size() / 16;
    const auto probes = std::min<std::size_t>(blocks, 64);
    std::size_t repeats = 0;
    for (std::size_t index = 0; index < probes; ++index) {
        const auto word =
            seed.substr(16 * (index * (blocks - 1) / (probes - 1)), 16);
        bool duplicate = false;
        for (std::size_t seen_index = 0; seen_index < used; ++seen_index) {
            if (seen[seen_index] == word) {
                duplicate = true;
                break;
            }
        }
        if (duplicate) {
            ++repeats;
        } else {
            seen[used++] = word;
        }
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
struct ResumeInput {
    RawDigits &out;
    std::size_t completed;
    std::size_t blocks;
    bool pmull;
    std::uint64_t &updates;
    MacroWork &work;
};
template <int M> void resume_raw_rectangle(ResumeInput input) {
    const auto &[out, completed, blocks, pmull, updates, work] = input;
    for (auto block = completed; block < blocks; block += kActionWordBits) {
        const auto lanes =
            static_cast<int>(std::min<std::size_t>(64, blocks - block));
        auto state = macro_detail::decode<M>(macro_detail::Port{});
        for (auto &digit : out) {
            digit = static_cast<std::uint8_t>(
                digitplanes<M>({state, digit, lanes, true, pmull}));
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
        for (std::size_t block = 0; block < blocks; block += kActionWordBits) {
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
            if (block && bank->pressure()) {
                reclaim();
            }
            try {
                const auto next =
                    bank->apply(root, macro_detail::Port{}, lanes);
#ifdef NUMBER_COMPILER_TEST_MACRO_REFUSAL
                if (macro_refuse_after_bands &&
                    completed >= *macro_refuse_after_bands) {
                    throw macro_detail::Refused{};
                }
#endif
                root = next.output;
            } catch (const macro_detail::Refused &) {
                reclaim();
                const auto next =
                    bank->apply(root, macro_detail::Port{}, lanes);
#ifdef NUMBER_COMPILER_TEST_MACRO_REFUSAL
                if (macro_refuse_after_bands &&
                    completed >= *macro_refuse_after_bands) {
                    throw macro_detail::Refused{};
                }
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
        if (macro_test_invalid_width && completed && !out.empty()) {
            out.pop_back();
        }
#endif
        if (out.size() != width) {
            if (!completed) {
                return std::nullopt;
            }
            throw std::logic_error(
                "completed macro rectangle has invalid width");
        }
        return out;
    } catch (const macro_detail::Refused &) {
        if (!completed) {
            return std::nullopt;
        }
        // One bounded bank refusal was handled by the exact continuation.
        ++work.refusals;
        // The bank and materialized word coexist during publication.
        RawDigits out;
        out.reserve(width);
        bank->append_numeric(root, out);
        ++work.numeric_materializations;
        work.bytes += out.capacity();
        if (out.size() != width) {
            throw std::logic_error(
                "completed macro rectangle has invalid width");
        }
        bank.reset();
        resume_raw_rectangle<M>({out, completed, blocks, pmull, updates, work});
        return out;
    }
}

inline std::string publish_text(const RawDigits &digits, MacroWork &work) {
    std::string out;
    out.reserve(digits.size());
    for (const auto digit : digits) {
        out.push_back(static_cast<char>('0' + digit));
    }
    work.bytes += out.capacity() + 1;
    ++work.text_publications;
    return out;
}

template <int M>
std::optional<std::string>
macro_rectangle(std::string_view source, std::size_t blocks,
                std::uint64_t &updates, MacroWork &work) {
    auto out = macro_rectangle_numeric<M>(source, blocks, updates, work);
    if (!out) {
        return std::nullopt;
    }
    return publish_text(*out, work);
}

template <int M>
std::optional<RawDigits>
try_macro_wave_numeric(const std::string &seed, std::size_t ticks,
                       std::uint64_t &updates, MacroWork &work,
                       std::optional<bool> source_promising = std::nullopt,
                       ReflectedSource *shared_source = nullptr) {
    const auto blocks = ticks / 4;
    const auto width = seed.size() + (4 * blocks);
    if (!blocks || !(source_promising ? *source_promising
                                      : promising_macro_source(seed, ticks))) {
        return std::nullopt;
    }
    ReflectedSource local_source(seed);
    auto &padded_source =
        (shared_source != nullptr ? *shared_source : local_source)
            .prepare(seed, work);
    padded_source.resize(width, '0');
    auto out = macro_rectangle_numeric<M>(padded_source, blocks, updates, work);
    if (!out) {
        ++work.refusals;
    }
    return out;
}

template <int M>
std::optional<std::string>
try_macro_wave(const std::string &seed, std::size_t ticks,
               std::uint64_t &updates, MacroWork &work,
               std::optional<bool> source_promising = std::nullopt) {
    auto out =
        try_macro_wave_numeric<M>(seed, ticks, updates, work, source_promising);
    if (!out) {
        return std::nullopt;
    }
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
    if (source.size() - position < probe) {
        return 0;
    }
    for (std::size_t candidate_period = 1;
         candidate_period <= cartier::max_period; ++candidate_period) {
        if (source.substr(position, probe - candidate_period) ==
            source.substr(position + candidate_period,
                          probe - candidate_period)) {
            return candidate_period;
        }
    }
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
    for (std::size_t position = 0;
         position + kActionWordBits <= source.size();) {
        const auto candidate_period = period(source, position);
        if (!candidate_period) {
            position += kActionWordBits;
            continue;
        }
        auto end = position + kActionWordBits;
        while (end < source.size() &&
               source[end] == source[end - candidate_period]) {
            ++end;
        }
        auto start = position;
        while (start > previous &&
               source[start - 1] == source[start - 1 + candidate_period]) {
            --start;
        }
        position = end;
        previous = end;
        if (end - start < ticks + kActionWordSlots) {
            continue;
        }
        auto point = cartier::canonical(source.substr(start, candidate_period));
        auto it = std::find_if(
            result.graphs.begin(), result.graphs.end(),
            [&](const Entry &entry) { return entry.key == point.word; });
        if (it == result.graphs.end()) {
            if (result.graphs.size() == max_regions) {
                return {};
            }
            auto graph = cartier::close<M>(
                point.word, {work.cartier_states, work.cartier_cells});
            result.graphs.push_back({point.word, std::move(graph)});
            it = result.graphs.end() - 1;
        }
        if (!it->cycle) {
            continue;
        }
        if (result.regions.size() == max_regions) {
            return {};
        }
        result.regions.push_back({
            start,
            end,
            static_cast<std::size_t>(it - result.graphs.begin()),
            point.phase,
        });
    }
    return result;
}

inline std::vector<macro_detail::BandRegion>
band(const Plan &plan, std::size_t before, std::size_t after) {
    std::vector<macro_detail::BandRegion> out;
    out.reserve(plan.regions.size());
    for (const auto &region : plan.regions) {
        const auto &cycle = plan.graphs[region.graph].cycle;
        if (!cycle) {
            throw std::logic_error("Cartier region lost its admitted graph");
        }
        const auto &graph = *cycle;
        const auto target = graph.power(after / 2, region.phase);
        out.push_back({
            region.begin + after,
            region.end,
            region.begin,
            before / 2,
            region.phase,
            &graph,
            cartier::rotate(target.word, target.phase),
        });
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
        if (roots[root_index]) {
            bank.append_numeric(roots[root_index], out);
        }
        if (root_index < final.size()) {
            const auto &region = final[root_index];
            const auto length = region.end - region.begin;
            const auto phase =
                (region.begin - region.origin) % region.pointed.size();
            for (std::size_t digit_index = 0; digit_index < length;
                 ++digit_index) {
                out.push_back(static_cast<std::uint8_t>(
                    region.pointed[(phase + digit_index) %
                                   region.pointed.size()] -
                    '0'));
            }
        }
    }
    return out;
}
} // namespace cartier_detail

// Cross-band quotient admission. The closed graph is acquired ONCE from
// the finite source. Only unresolved seam roots enter the existing bank.
// Their moving input cuts and outgoing live ports are derived directly
// from graph powers. No intermediate protected interior is constructed.
template <int M> struct CartierBandContext {
    using Bank = macro_detail::Bank<M>;
    std::unique_ptr<Bank> &bank;
    std::vector<macro_detail::Id> &roots;
    cartier_detail::Plan &plan;
    MacroWork &work;
    std::uint64_t &updates;
    std::size_t width;
    bool pmull;
    std::size_t before;
    std::size_t after;
    int lanes;
    void reclaim() {
        auto fresh = std::make_unique<Bank>(width, pmull, work, updates);
        auto imported = roots;
        auto relocation = fresh->relocation(*bank);
        for (auto &root : imported) {
            if (root != 0U) {
                root = fresh->import(*bank, root, relocation);
#ifdef NUMBER_COMPILER_TEST_MACRO_REFUSAL
                macro_detail::cartier_test_fault(1);
#endif
            }
        }
        fresh->retain_live(*bank, relocation);
        roots = std::move(imported);
        bank = std::move(fresh);
        ++work.reclaims;
    }
    void evaluate() {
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
                root = bank->extend(root, bank->width(root) + after - before,
                                    regions[root_index], before);
            }
            const auto inlet =
                root_index != 0U ? regions[root_index - 1].template outlet<M>({
                                       plan.regions[root_index - 1].end,
                                       lanes,
                                       work,
                                   })
                                 : macro_detail::Port{};
            next.push_back(root != 0U ? bank->apply(root, inlet, lanes).output
                                      : 0);
#ifdef NUMBER_COMPILER_TEST_MACRO_REFUSAL
            macro_detail::cartier_test_fault(2);
#endif
        }
#ifdef NUMBER_COMPILER_TEST_MACRO_REFUSAL
        // Enter the reclaim path to test failure midway through import.
        if (macro_detail::cartier_fault == 1) {
            macro_detail::cartier_test_fault(1);
        }
#endif
        roots = std::move(next);
    }
};
template <int M> struct InitialRoots {
    cartier_detail::Plan &plan;
    std::string &padded_source;
    std::unique_ptr<macro_detail::Bank<M>> &bank;
    std::vector<macro_detail::Id> &roots;
    std::size_t width;
};
template <int M> void build_initial_roots(InitialRoots<M> input) {
    const auto &[plan, padded_source, bank, roots, width] = input;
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
}
inline std::size_t covered_columns(const cartier_detail::Plan &plan,
                                   std::size_t ticks) {
    std::size_t covered = 0;
    for (const auto &region : plan.regions) {
        covered += region.end - region.begin - ticks;
    }
    return covered;
}
template <int M>
std::optional<RawDigits>
try_cartier_wave_numeric(const std::string &seed, std::size_t ticks,
                         std::uint64_t &updates, MacroWork &work,
                         std::optional<bool> source_promising = std::nullopt,
                         ReflectedSource *shared_source = nullptr) {
    work.committed_blocks = 0;
    work.resumed_blocks = 0;
    ticks = (ticks / 4) * 4;
    // The older exact macro bank remains faster for long, narrow x5
    // requests; no eager dense cutover is forced on those sources. This
    // is a measured scheduling gate, separate from the exact proof guard.
    const std::size_t width_ratio = (M == 5 && ticks >= 4096) ? 8 : 4;
    if (ticks < kActionMinimumWidth || seed.size() < width_ratio * ticks ||
        !(source_promising ? *source_promising
                           : promising_macro_source(seed, ticks))) {
        return std::nullopt;
    }
    const auto width = seed.size() + ticks;
    ReflectedSource local_source(seed);
    auto &padded_source =
        (shared_source != nullptr ? *shared_source : local_source)
            .prepare(seed, work);
    auto plan = cartier_detail::plan<M>(padded_source, ticks, work);
    // At most eight 64-state graphs and eight fixed 512-slot word tables,
    // including marked joint ports, the vector records retaining those
    // ports, and a temporary region during vector insertion.
    static_assert(
        ((cartier_detail::max_regions + 1) * sizeof(macro_detail::BandRegion)) +
            (cartier_detail::max_regions * cartier::max_states *
             (sizeof(cartier::Point) + kActionMinimumBands +
              sizeof(std::vector<std::uint16_t>))) <=
        kActionWorkLimit);
    // Include simultaneous committed/imported root vectors explicitly.
    const std::uint64_t overhead =
        262144 + (8 * width) +
        (2 * (cartier_detail::max_regions + 1) * sizeof(macro_detail::Id));
    work.bytes = std::max(work.bytes, overhead);
    const auto covered = covered_columns(plan, ticks);
    if (covered < width / 3) {
        return std::nullopt;
    }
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
        build_initial_roots<M>({plan, padded_source, bank, roots, width});
        for (std::size_t block = 0; block < ticks / 4;
             block += kActionWordBits) {
            const auto lanes = static_cast<int>(
                std::min<std::size_t>(64, (ticks / 4) - block));
            const auto before = 4 * block;
            const auto after = before + (4 * static_cast<std::size_t>(lanes));
            CartierBandContext<M> band_context{
                bank,  roots, plan,   work,  updates,
                width, pmull, before, after, lanes,
            };
            if (block && bank->pressure()) {
                band_context.reclaim();
            }
            try {
                band_context.evaluate();
            } catch (const macro_detail::Refused &) {
                band_context.reclaim();
                band_context.evaluate();
            }
            completed += static_cast<std::size_t>(lanes);
            work.committed_blocks = completed;
#ifdef NUMBER_COMPILER_TEST_MACRO_REFUSAL
            macro_detail::cartier_completed = completed;
#endif
            ++work.bands;
            for (const auto &region : plan.regions) {
                work.cartier_band_words += region.end - region.begin - after;
            }
        }
        auto out = cartier_detail::assemble(plan, ticks, *bank, roots, width);
        ++work.numeric_materializations;
        work.bytes += out.capacity();
#ifdef NUMBER_COMPILER_TEST_MACRO_REFUSAL
        if (macro_test_invalid_width && completed && !out.empty()) {
            out.pop_back();
        }
#endif
        if (out.size() != width) {
            work.bytes += overhead;
            if (!completed) {
                return std::nullopt;
            }
            throw std::logic_error(
                "completed cartier rectangle has invalid width");
        }
        work.cartier_regions = plan.regions.size();
        work.cartier_digits = covered;
        work.bytes += overhead;
        return out;
    } catch (const macro_detail::Refused &) {
        work.bytes += overhead;
        if (!completed) {
            return std::nullopt;
        }
        ++work.refusals;
        auto out =
            cartier_detail::assemble(plan, 4 * completed, *bank, roots, width);
        ++work.numeric_materializations;
        work.bytes += out.capacity();
        if (out.size() != width) {
            throw std::logic_error(
                "completed cartier rectangle has invalid width");
        }
        bank.reset();
        resume_raw_rectangle<M>(
            {out, completed, ticks / 4, pmull, updates, work});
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
    if (!out) {
        return std::nullopt;
    }
    return publish_text(*out, work);
}
} // namespace reflected_multiply::dense
#endif
