#ifndef NUMBER_COMPILER_NATIVE_PRIME_BALANCED_DETAIL_HPP
#define NUMBER_COMPILER_NATIVE_PRIME_BALANCED_DETAIL_HPP

#include "../native_common/hash_mix.hpp"
#include "prime_context.hpp"
#include "wordram_band.hpp"
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <map>
#include <vector>

namespace {
constexpr U initial_profile_capacity = 16;
constexpr U smallest_uncovered_prime = 11;
constexpr U max_root_bisections = 40;
constexpr int simd_dot_min_degree = 8;
constexpr U sieve_segment_last_offset = 16383;
constexpr U maximum_cache_capacity = 65536;
constexpr U hybrid_width_factor = 32;
constexpr U maximum_state_limit = 1000000;
constexpr U maximum_hex_multiplier = 0x7fffffffULL;
constexpr unsigned hex_width_bits = 55U;
constexpr int swapped_hex_digit = 11;
struct Profile {
    U cap = 0;
    // Degree-major convolution is written directly into the transposed
    // prefix table. Point coefficients are adjacent prefix differences.
    std::vector<V> pref;
    U rows() const { return pref.size(); }
    void clear() {
        std::vector<V>().swap(pref);
        cap = 0;
    }
    void ensure(U upper, Budget &budget) {
        U need = std::max<U>(initial_profile_capacity, 4 * root2(upper));
        if (cap >= need) {
            ++budget.s.hits;
            return;
        }
        U next = initial_profile_capacity;
        while (next < need) {
            next *= 2;
        }
        U rank_count = wheel.rank(next);
        U size = rank_count + 1;
        // Old profile is invalidated before growth. A rejected build never
        // publishes a partial coefficient table.
        budget.release(rows());
        clear();
        budget.reserve(size);
        budget.tick(size);
        std::vector<V> out(size);
        budget.tick(rank_count);
        for (U rank_index = 2; rank_index <= rank_count; ++rank_index) {
            out[rank_index][1] = rank_index - 1;
        }
        int max_degree = 1;
        U minimum_product = smallest_uncovered_prime;
        while (minimum_product <= next / smallest_uncovered_prime) {
            minimum_product *= smallest_uncovered_prime;
            ++max_degree;
        }
        for (int degree_index = 2; degree_index <= max_degree; ++degree_index) {
            const auto component = static_cast<std::size_t>(degree_index);
            U last = wheel.rank(next / smallest_uncovered_prime);
            budget.tick(last);
            for (U rank_index = 2; rank_index <= last; ++rank_index) {
                U multiplicity = out[rank_index][component - 1] -
                                 out[rank_index - 1][component - 1];
                if (multiplicity == 0U) {
                    continue;
                }
                U factor = wheel.unit(rank_index);
                U end = wheel.rank(next / factor);
                budget.tick(end - 1);
                budget.s.products += end - 1;
                for (U factor_index = 2; factor_index <= end; ++factor_index) {
                    out[wheel.rank(factor * wheel.unit(factor_index))]
                       [component] += multiplicity;
                }
            }
            budget.tick(rank_count);
            for (U rank_index = 1; rank_index <= rank_count; ++rank_index) {
                out[rank_index][component] += out[rank_index - 1][component];
            }
        }
        pref.swap(out);
        cap = next;
        ++budget.s.builds;
    }
};
// Request-local, bounded two-way table. Both terminal degrees share an
// endpoint slot; signed coefficients and rank/horizon are never part of its
// identity. The fixed wheel and ordinary channel are implicit in the owner.
struct TerminalCache {
    enum Mode : std::uint8_t { OFF, PAIR_ONLY, JOINT };
    struct Entry {
        U cut = 0, pair = 0, triple_local = 0, tail = 0, mask = 0;
    };
    static_assert(sizeof(Entry) <= sizeof(V));
    int mode = OFF;
    U capacity = 0;
    std::vector<Entry> slots;
    U rows() const { return slots.size(); }
    bool admit(Budget &budget) {
        if ((mode == 0) || budget.cache_blocked) {
            return false;
        }
        if (!slots.empty()) {
            return true;
        }
        // Allocate only upon a live terminal demand, leaving room for the
        // current frontier. Work and state limits precede the allocation.
        if (capacity > (budget.state_limit - budget.live) / 2 ||
            capacity > budget.work_limit - budget.s.work) {
            budget.cache_blocked = true;
            return false;
        }
        budget.reserve(capacity);
        budget.tick(capacity);
        slots.resize(capacity);
        return true;
    }
    static void discard(void *owner, Budget &budget) {
        auto &self = *static_cast<TerminalCache *>(owner);
        U row_count = self.rows();
        if (row_count == 0U) {
            return;
        }
        std::vector<Entry>().swap(self.slots);
        budget.release(row_count);
        budget.cache_blocked = true;
        ++budget.s.cache_discards;
    }
    Entry &slot(U cut, Budget &budget) {
        // Constant two-entry bucket probe, metered as one bounded operation.
        budget.tick();
        U hash = number_compiler::native::mix64(cut);
        Entry *first_entry = &slots[2 * (hash & ((capacity / 2) - 1))];
        Entry *second_entry = first_entry + 1;
        if (first_entry->cut == cut) {
            return *first_entry;
        }
        if (second_entry->cut == cut) {
            return *second_entry;
        }
        // Larger cuts have more expensive pair terminals. Protect them
        // against a scan of smaller reciprocal cuts; no correctness depends
        // on the replacement policy.
        return first_entry->cut <= second_entry->cut ? *first_entry
                                                     : *second_entry;
    }
    bool get(U cut, unsigned degree, U &result, Budget &budget,
             U *tail = nullptr) {
        if ((degree == 3 && mode != JOINT) || !admit(budget)) {
            return false;
        }
        auto &entry = slot(cut, budget);
        if (entry.cut == cut && ((entry.mask & (U(1) << degree)) != 0U)) {
            result = degree == 3 ? entry.triple_local : entry.pair;
            if (tail != nullptr) {
                *tail = entry.tail;
            }
            (degree == 2 ? budget.s.pair_hits : budget.s.triple_hits)++;
            return true;
        }
        (degree == 2 ? budget.s.pair_misses : budget.s.triple_misses)++;
        return false;
    }
    struct Value {
        U cut;
        unsigned degree;
        U result;
    };
    void put(Value value, Budget &budget, U tail = 0) {
        const auto [cut, degree, result] = value;
        if (slots.empty() || (degree == 3 && mode != JOINT)) {
            return;
        }
        auto &entry = slot(cut, budget);
        if (entry.cut > cut) {
            return;
        }
        if (entry.cut != cut) {
            if (entry.cut != 0U) {
                ++budget.s.cache_replacements;
            }
            entry = {};
            entry.cut = cut;
        }
        if (degree == 3) {
            entry.triple_local = result;
            entry.tail = tail;
        } else {
            entry.pair = result;
        }
        entry.mask |= U(1) << degree;
        ++budget.s.cache_writes;
    }
};
struct Session {
    Profile profile;
    TerminalCache terminals;
    U rows() const { return profile.rows() + terminals.rows(); }
};

U pair_count(Session &session, U cut, Budget &budget) {
    if (cut <= session.profile.cap) {
        budget.tick();
        return session.profile.pref[wheel.rank(cut)][2];
    }
    U result;
    if (session.terminals.get(cut, 2, result, budget)) {
        return result;
    }
    U kr = wheel.rank(root2(cut));
    const auto &prefix = session.profile.pref[kr];
    U sum = 0;
    budget.tick(kr - 1);
    budget.s.visits += kr - 1;
    budget.s.pair_probes += kr - 1;
    ++budget.s.pairs;
    for (U rank_index = 2; rank_index <= kr; ++rank_index) {
        sum += wheel.base(cut / wheel.unit(rank_index));
    }
    result = (2 * sum) - (prefix[1] * prefix[1]);
    session.terminals.put({cut, 2, result}, budget);
    return result;
}

bool zero(const V &coefficients) {
    return std::all_of(coefficients.begin() + 1, coefficients.end(),
                       [](U coefficient) { return !coefficient; });
}

struct BalancedFrontier {
    Budget &budget;
    const V &minprod;
    std::map<U, V, std::greater<U>> &frontier;
    void add(U cut, const V &coefficients, int maxj) {
        budget.tick(); // one bounded vector contraction/merge attempt
        V live{};
        bool any = false;
        for (int component_index = 1; component_index <= maxj;
             ++component_index) {
            if ((coefficients[static_cast<std::size_t>(component_index)] !=
                 0U) &&
                cut >= minprod[static_cast<std::size_t>(component_index)]) {
                live[static_cast<std::size_t>(component_index)] =
                    coefficients[static_cast<std::size_t>(component_index)];
                any = true;
            }
        }
        if (!any) {
            return;
        }
        auto it = frontier.find(cut);
        if (it == frontier.end()) {
            budget.reserve(1);
            frontier.emplace(cut, live);
            ++budget.s.inserted;
        } else {
            for (int component_index = 1; component_index <= maxj;
                 ++component_index) {
                it->second[static_cast<std::size_t>(component_index)] +=
                    live[static_cast<std::size_t>(component_index)];
            }
            if (zero(it->second)) {
                frontier.erase(it);
                budget.release(1);
                ++budget.s.canceled;
            }
        }
    }
};

struct SeedRequest {
    U lower_cut;
    U upper_cut;
    U scale;
    int degree;
    const V &minprod;
    Budget &budget;
    BalancedFrontier &merge;
};
struct SeedSide {
    int exponent;
    int mu;
    int side;
};
void seed_balanced_side(SeedRequest request, SeedSide selected) {
    const auto &[lower_cut, upper_cut, scale, degree, minprod, budget, merge] =
        request;
    const auto [exponent, mu, side] = selected;
    budget.tick(exponent == 1 ? 1U
                              : max_root_bisections * static_cast<U>(exponent));
    U cut = wheel.canon(root((side != 0) ? lower_cut : upper_cut, exponent));
    V coefficients{};
    for (int degree_index = 1;
         exponent * degree_index <= degree &&
         cut >= minprod[static_cast<std::size_t>(degree_index)];
         ++degree_index) {
        budget.tick();
        int sign =
            ((side != 0) ? -1 : 1) * mu * (((degree_index % 2) != 0) ? 1 : -1);
        coefficients[static_cast<std::size_t>(degree_index)] =
            U(sign) * (scale / U(exponent * degree_index));
    }
    merge.add(cut, coefficients, degree / exponent);
}
void seed_balanced_frontier(SeedRequest request) {
    const int degree = request.degree;
    Budget &budget = request.budget;
    std::array<int, coefficient_slots> mu{};
    mu[1] = 1;
    for (int exponent = 1; exponent <= degree; ++exponent) {
        for (int component_index = 2 * exponent; component_index <= degree;
             component_index += exponent) {
            budget.tick();
            mu[static_cast<std::size_t>(component_index)] -=
                mu[static_cast<std::size_t>(exponent)];
        }
    }
    for (int exponent = 1; exponent <= degree; ++exponent) {
        if (mu[static_cast<std::size_t>(exponent)] == 0) {
            continue;
        }
        for (int side = 0; side < 2; ++side) {
            seed_balanced_side(
                request,
                {exponent, mu[static_cast<std::size_t>(exponent)], side});
        }
    }
}

struct BalancedVisit {
    Session &session;
    Budget &budget;
    BalancedFrontier &merge;
    const std::vector<V> &pref;
    const V &minprod;
    const V &coefficients;
    const V &prefix;
    U &acc;
    U cut;
    U cap;
    U kr;
    int kmax;
    int childmax;
    U last = 0;
    V pending{};
    void flush() {
        merge.add(last, pending, childmax);
        pending = {};
    }
    struct CachedHit {
        U value;
        U tail;
    };
    void cached_hit(CachedHit hit) {
        const auto [a3, tail] = hit;
        acc += coefficients[3] * a3;
        if (coefficients[2] != 0U) {
            acc += coefficients[2] * pair_count(session, cut, budget);
        }
        if (tail >= 2) {
            ++budget.s.partial_hits;
            for (U rank_index = 2; rank_index <= tail; ++rank_index) {
                budget.tick();
                ++budget.s.residual_probes;
                U quotient = cut / wheel.unit(rank_index);
                if (quotient <= cap) {
                    acc += coefficients[3] * pref[wheel.rank(quotient)][2];
                } else {
                    U canonical_cut = wheel.canon(quotient);
                    if (canonical_cut != last) {
                        flush();
                        last = canonical_cut;
                    }
                    pending[2] += coefficients[3];
                }
            }
            flush();
        }
    }
    void cached_miss(U a2) {
        bool need2 = (coefficients[2] != 0U) &&
                     !session.terminals.get(cut, 2, a2, budget);
        ++budget.s.triples;
        budget.tick(2);
        U local = 0;
        U sum2 = 0;
        if (need2) {
            budget.s.shared_pair_probes += kr - 1;
        }
        for (U rank_index = 2; rank_index <= kr; ++rank_index) {
            budget.tick(2);
            ++budget.s.visits;
            ++budget.s.triple_probes;
            budget.s.contractions += 2;
            U quotient = cut / wheel.unit(rank_index);
            U base = wheel.base(quotient);
            U local_coefficient = pref[rank_index][2] - pref[rank_index - 1][2];
            local += local_coefficient * base;
            if (need2) {
                sum2 += base;
            }
            if (quotient <= cap) {
                local += pref[wheel.rank(quotient)][2];
            } else {
                U canonical_cut = wheel.canon(quotient);
                if (canonical_cut != last) {
                    flush();
                    last = canonical_cut;
                }
                pending[2] += coefficients[3];
            }
        }
        flush();
        if (need2) {
            a2 = (2 * sum2) - (prefix[1] * prefix[1]);
            session.terminals.put({cut, 2, a2}, budget);
        }
        local -= prefix[1] * prefix[2];
        acc += (coefficients[2] * a2) + (coefficients[3] * local);
        // A3 = local + sum of A2 at the high reciprocal cuts.
        // The tail is a geometric cut, not a survival/occurrence
        // count. Its formula remains valid after profile growth.
        U end = (last != 0U) ? wheel.rank(std::min(root2(cut), cut / (cap + 1)))
                             : 0;
        session.terminals.put({cut, 3, local}, budget, end);
    }
    void triple() {
        if (session.terminals.mode == TerminalCache::JOINT &&
            session.terminals.admit(budget)) {
            U a3 = 0;
            U a2 = 0;
            U tail = 0;
            if (session.terminals.get(cut, 3, a3, budget, &tail)) {
                cached_hit({a3, tail});
            } else {
                cached_miss(a2);
            }
            return;
        }
        ++budget.s.triples;
        budget.tick(2);
        acc -= (coefficients[2] * prefix[1] * prefix[1]) +
               (coefficients[3] * prefix[1] * prefix[2]);
        if (coefficients[2] != 0U) {
            budget.s.shared_pair_probes += kr - 1;
        }
        for (U rank_index = 2; rank_index <= kr; ++rank_index) {
            budget.tick(2);
            ++budget.s.visits;
            ++budget.s.triple_probes;
            budget.s.contractions += 2;
            U quotient = cut / wheel.unit(rank_index);
            U a2 = pref[rank_index][2] - pref[rank_index - 1][2];
            acc += ((2 * coefficients[2]) + (coefficients[3] * a2)) *
                   wheel.base(quotient);
            if (quotient <= cap) {
                acc += coefficients[3] * pref[wheel.rank(quotient)][2];
            } else {
                U canonical_cut = wheel.canon(quotient);
                if (canonical_cut != last) {
                    flush();
                    last = canonical_cut;
                }
                pending[2] += coefficients[3];
            }
        }
        flush();
    }
    V transfer_at(U rank_index,
                  const std::array<int, coefficient_slots> &active,
                  int nactive) {
        V transfer{};
        const V &hi = pref[rank_index];
        const V &lo = pref[rank_index - 1];
        // Three-diagonal contraction: all live degrees share this walk.
        for (int active_index = 0; active_index < nactive; ++active_index) {
            int degree_index = active[static_cast<std::size_t>(active_index)];
            int lower_degree = degree_index / 2;
            int upper_degree = degree_index - lower_degree;
            if (lower_degree == upper_degree) {
                transfer[static_cast<std::size_t>(lower_degree)] +=
                    2 * coefficients[static_cast<std::size_t>(degree_index)] *
                    (hi[static_cast<std::size_t>(lower_degree)] -
                     lo[static_cast<std::size_t>(lower_degree)]);
            } else {
                transfer[static_cast<std::size_t>(upper_degree)] +=
                    coefficients[static_cast<std::size_t>(degree_index)] *
                    (hi[static_cast<std::size_t>(lower_degree)] -
                     lo[static_cast<std::size_t>(lower_degree)]);
                transfer[static_cast<std::size_t>(lower_degree)] +=
                    coefficients[static_cast<std::size_t>(degree_index)] *
                    (hi[static_cast<std::size_t>(upper_degree)] -
                     lo[static_cast<std::size_t>(upper_degree)]);
            }
        }
        return transfer;
    }
    void higher() {
        std::array<int, coefficient_slots> active{};
        int nactive = 0;
        int minj = coefficient_slots;
        for (int degree_index = 2; degree_index <= kmax; ++degree_index) {
            if (coefficients[static_cast<std::size_t>(degree_index)] != 0U) {
                budget.tick();
                int lower_degree = degree_index / 2;
                int upper_degree = degree_index - lower_degree;
                acc -= coefficients[static_cast<std::size_t>(degree_index)] *
                       prefix[static_cast<std::size_t>(lower_degree)] *
                       prefix[static_cast<std::size_t>(upper_degree)];
                active[static_cast<std::size_t>(nactive++)] = degree_index;
                minj = std::min(minj, lower_degree);
            }
        }
        U start = std::max<U>(
            2, wheel.rank(minprod[static_cast<std::size_t>(minj)] - 1) + 1);
        for (U rank_index = start; rank_index <= kr; ++rank_index) {
            budget.tick(1U + static_cast<U>(nactive));
            ++budget.s.visits;
            budget.s.contractions += static_cast<U>(nactive);
            V transfer = transfer_at(rank_index, active, nactive);
            if (zero(transfer)) {
                continue;
            }
            U quotient = cut / wheel.unit(rank_index);
            if (transfer[1] != 0U) {
                acc += transfer[1] * wheel.base(quotient);
            }
            if (quotient <= cap) {
                const V &child_prefix = pref[wheel.rank(quotient)];
                budget.tick(static_cast<U>(childmax - 1));
                for (int component_index = 2; component_index <= childmax;
                     ++component_index) {
                    acc +=
                        transfer[static_cast<std::size_t>(component_index)] *
                        child_prefix[static_cast<std::size_t>(component_index)];
                }
            } else {
                U canonical_cut = wheel.canon(quotient);
                if (canonical_cut != last) {
                    flush();
                    last = canonical_cut;
                }
                for (int component_index = 2; component_index <= childmax;
                     ++component_index) {
                    if (canonical_cut >=
                        minprod[static_cast<std::size_t>(component_index)]) {
                        pending[static_cast<std::size_t>(component_index)] +=
                            transfer[static_cast<std::size_t>(component_index)];
                    }
                }
            }
        }
        flush();
    }
};

struct BalancedDrain {
    Session &session;
    Budget &budget;
    BalancedFrontier &merge;
    const std::vector<V> &pref;
    const V &minprod;
    std::map<U, V, std::greater<U>> &frontier;
    U &acc;
    U cap;
    int degree;
    void run() {
        while (!frontier.empty()) {
            budget.tick();
            auto it = frontier.begin();
            U cut = it->first;
            V coefficients = it->second;
            frontier.erase(it);
            budget.release(1);
            ++budget.s.expanded;
            int kmax = degree;
            while ((kmax != 0) &&
                   (coefficients[static_cast<std::size_t>(kmax)] == 0U)) {
                --kmax;
            }
            if (cut <= cap) {
                const V &prefix = pref[wheel.rank(cut)];
                budget.tick(static_cast<U>(kmax));
                // Small active-degree responses do not justify a full SIMD
                // packet.
                if (kmax < simd_dot_min_degree) {
                    for (int degree_index = 1; degree_index <= kmax;
                         ++degree_index) {
                        acc += coefficients[static_cast<std::size_t>(
                                   degree_index)] *
                               prefix[static_cast<std::size_t>(degree_index)];
                    }
                } else {
                    acc += dot16(coefficients, prefix, wordram_isa(false));
                }
                continue;
            }
            if (coefficients[1] != 0U) {
                acc += coefficients[1] * wheel.base(cut);
            }
            if (kmax < 2) {
                continue;
            }
            U kr = wheel.rank(root2(cut));
            const V &prefix = pref[kr];
            if (kmax == 2) {
                acc += coefficients[2] * pair_count(session, cut, budget);
                continue;
            }
            BalancedVisit visit{
                session, budget, merge, pref, minprod, coefficients,   prefix,
                acc,     cut,    cap,   kr,   kmax,    (kmax + 1) / 2,
            };
            if (kmax == 3) {
                visit.triple();
            } else {
                visit.higher();
            }
        }
    }
};

} // namespace

#endif
