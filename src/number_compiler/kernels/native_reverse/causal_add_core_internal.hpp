#ifndef NUMBER_COMPILER_CAUSAL_ADD_CORE_INTERNAL_HPP
#define NUMBER_COMPILER_CAUSAL_ADD_CORE_INTERNAL_HPP

#include "../native_common/bitplane_word.hpp"
#include "causal_add.hpp"
#include "pair_half_kick.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <limits>
#include <stdexcept>
#include <unordered_map>
#include <utility>
#include <vector>

namespace causal_add {
namespace {
using U = std::uint64_t;
using I = std::uint32_t;
using Byte = std::uint8_t;
using Word = std::vector<Byte>;
constexpr int MAX_HEIGHT = 7;
constexpr int MAX_BLOCK = 4;
constexpr int decimal_radix = 10;
constexpr int decimal_square = 100;
constexpr int max_digit = 9;
constexpr unsigned max_digit_u = 9U;
constexpr int pair_radix = 19;
constexpr unsigned pair_radix_u = 19U;
constexpr unsigned max_pair_sum = 18U;
constexpr int hinge_choices = 11;
constexpr unsigned packed_symbol_bits = 5U;
constexpr unsigned packed_low_mask = 31U;
constexpr unsigned packed_left_mask = 15U;
constexpr unsigned packed_state_mask = 255U;
constexpr unsigned packed_growth_shift = 17U;
constexpr int packed_word_bits_i = 32;
constexpr unsigned packed_word_bits = 64U;
constexpr unsigned join_end_shift = 9U;
constexpr unsigned join_row_shift = 18U;
constexpr unsigned join_mask = 511U;
constexpr int max_field_extent = 100000000;
constexpr int max_half_extent = 50000000;
constexpr int max_folded_steps = 65536;
constexpr unsigned audit_probe_start = 128U;
constexpr unsigned frontier_probe_start = 4096U;
constexpr unsigned deep_band_height = 16U;
constexpr int max_guard_returns = 512;
void require(bool condition, const char *message) {
    if (!condition) {
        throw std::runtime_error(message);
    }
}
using phase::carry;
U checked_product(U left, U right) {
    require((left == 0U) || right <= std::numeric_limits<U>::max() / left,
            "table size overflow");
    return left * right;
}
struct Budget {
    U cap, held = 0, peak = 0;
    void take(U amount) {
        require(amount <= cap - held, "causal quotient table budget exceeded");
        held += amount;
        peak = std::max(peak, held);
    }
    void release(U amount) {
        require(amount <= held, "table budget underflow");
        held -= amount;
    }
};
using Row = std::array<I, pair_radix>;
struct Level {
    std::vector<U> nodes;
    std::vector<Row> append;
    unsigned shift = 5;
    U mask = 31;
    U edge(I id, int branch) const {
        return (nodes[id] >> (shift * unsigned(branch))) & mask;
    }
};
// Canonical residual response: output/child for both current return bits.
// Build the universal automaton before the source strip is traversed.
inline std::vector<Level> compile_levels(int height, Budget &budget,
                                         Work &work) {
    std::vector<Level> levels(1);
    levels[0].nodes = {0};
    levels[0].append = {Row{}};
    for (int depth = 1; depth <= height; ++depth) {
        const auto &prev = levels.back();
        Level current;
        current.shift = unsigned(int(packed_symbol_bits) +
                                 std::bit_width(U(prev.nodes.size() - 1)));
        require(current.shift <= packed_word_bits_i,
                "causal response key overflow");
        current.mask = bitplane_word::ones(current.shift);
        std::unordered_map<U, I> interner;
        // 160 bytes per provisional node covers the row/key vectors,
        // amortized vector capacity, interner node and hash buckets.
        constexpr U node_charge = 320;
        auto intern = [&](U key) {
            auto it = interner.find(key);
            if (it != interner.end()) {
                return it->second;
            }
            budget.take(node_charge);
            require(current.nodes.size() < std::numeric_limits<I>::max(),
                    "too many causal states");
            I id = I(current.nodes.size());
            current.nodes.push_back(key);
            interner.emplace(key, id);
            ++work.states;
            return id;
        };
        // Empty exterior prefix: forward inlet zero, birth=return bit,
        // shifted digit is 1 on birth. No physical row is constructed.
        intern(U(4) << current.shift);
        for (I node_index = 0; node_index < current.nodes.size();
             ++node_index) {
            U key = current.nodes[node_index];
            Row row{};
            for (int pair_sum = 0; pair_sum < pair_radix; ++pair_sum) {
                U result = 0;
                for (int branch = 0; branch < 2; ++branch) {
                    U old = (key >> (current.shift *
                                     unsigned(carry(pair_sum, branch)))) &
                            current.mask;
                    int output = int(old & packed_low_mask);
                    int reverse_carry = output % 2;
                    int high = output / 2;
                    const auto gate =
                        phase::cell({pair_sum, reverse_carry, branch, high});
                    I child = prev.append[old >> packed_symbol_bits]
                                         [std::size_t(gate.next)];
                    int symbol =
                        gate.forward + (2 * ((high != 0) ? 1 + gate.high : 0));
                    result |= ((U(child) * packed_word_bits_i) + U(symbol))
                              << (current.shift * unsigned(branch));
                }
                row[std::size_t(pair_sum)] = intern(result);
                ++work.transition_cells;
            }
            current.append.push_back(row);
        }
        // Keep charging the conservative bound for the whole request; only
        // the response keys and transition rows remain live after interning.
        levels.push_back(std::move(current));
    }
    return levels;
}
struct Cell {
    int sum, low, left, growth;
};
I pack_cell(Cell cell) {
    return I(cell.sum) | (I(cell.low) << packed_symbol_bits) |
           (I(cell.left) << join_end_shift) |
           (I(cell.growth) << packed_growth_shift);
}
Cell unpack_cell(I packed) {
    return {
        int(packed & packed_low_mask),
        int((packed >> packed_symbol_bits) & packed_left_mask),
        int((packed >> join_end_shift) & packed_state_mask),
        int(packed >> packed_growth_shift),
    };
}
using Cells = std::vector<I>;
// Bottom-up temporal composition of one-column pullback responses.
// Each table cell is computed once from a smaller canonical action, not
// from an actual source occurrence or a loop through its temporal rows.
inline std::vector<Cells> compile_cells(const std::vector<Level> &levels,
                                        Budget &budget, Work &work) {
    std::vector<Cells> all(1);
    for (int height = 1; height < int(levels.size()); ++height) {
        U ports = U(1) << unsigned(height);
        U size = checked_product(
            checked_product(levels[std::size_t(height)].nodes.size(),
                            pair_radix),
            ports);
        budget.take(checked_product(size, sizeof(I)));
        Cells cells(size);
        for (I node_index = 0;
             node_index < levels[std::size_t(height)].nodes.size();
             ++node_index) {
            for (int pair_sum = 0; pair_sum < pair_radix; ++pair_sum) {
                for (U inlet_bits = 0; inlet_bits < ports; ++inlet_bits) {
                    int branch = int(inlet_bits & 1U);
                    int left = carry(pair_sum, branch);
                    U edge = levels[std::size_t(height)].edge(node_index, left);
                    int reverse_carry = int(edge & 1U);
                    int high = int((edge & packed_low_mask) >> 1U);
                    const auto gate =
                        phase::cell({pair_sum, reverse_carry, branch, high});
                    int low = gate.low;
                    int next = gate.next;
                    Cell cell = {next, low, left, int(high != 0)};
                    if (height > 1) {
                        U addr = ((((edge >> packed_symbol_bits) * pair_radix) +
                                   U(next)) *
                                  (ports >> 1U)) +
                                 (inlet_bits >> 1U);
                        cell = unpack_cell(all[std::size_t(height - 1)][addr]);
                        cell.left =
                            int((unsigned(cell.left) << 1U) | unsigned(left));
                        cell.growth += int(high != 0);
                    }
                    cells[(((U(node_index) * pair_radix) + U(pair_sum)) *
                           ports) +
                          inlet_bits] = pack_cell(cell);
                    ++work.endpoint_cells;
                }
            }
        }
        all.push_back(std::move(cells));
    }
    return all;
}
// The hinge summarizes the exact center and birth response of an ordered
// band. It retains both incoming carry ports and the number of width births.
struct Hinge {
    U digits = 0;
    unsigned ports = 0, births = 0;
};
using Hinges = std::vector<Hinge>;
U decimal_power(unsigned exponent) {
    U result = 1;
    while (exponent-- != 0U) {
        result *= decimal_radix;
    }
    return result;
}
struct HingeContext {
    const Level &lv;
    const Level &prev;
    const std::vector<Hinges> &all;
    const std::vector<Cells> &cells;
    std::size_t height;
    I node_index;
    int reverse_carry;
};
Hinge compile_hinge(HingeContext context, int center_digit) {
    const auto &[lv, prev, all, cells, height, node_index, reverse_carry] =
        context;
    const int branch =
        center_digit < 0 ? reverse_carry : int(center_digit >= 5);
    const U edge = lv.edge(node_index, branch);
    const I child = I(edge >> 5U);
    const int high = int((edge & 31U) >> 1U);
    const bool born = high != 0;
    const int center =
        center_digit < 0 ? -1 : ((2 * center_digit) + reverse_carry) % 10;
    Hinge out;
    if (born && center_digit >= 0) {
        const int outer_digit = high - 1;
        const int sum = center + outer_digit;
        if (height == 1) {
            out.digits = U(center) + (decimal_radix * U(outer_digit));
        } else {
            const auto &next =
                all[height - 1]
                   [U(prev.append[child][std::size_t(sum)]) * hinge_choices];
            const Cell cell = unpack_cell(
                cells[height - 1]
                     [(((U(child) * 19) + U(sum)) * (U(1) << (height - 1))) +
                      next.ports]);
            require(cell.growth == int(next.births),
                    "hinge pullback width mismatch");
            require(cell.sum >= cell.low && cell.sum - cell.low <= max_digit,
                    "invalid hinge digit");
            out = {
                U(cell.low) + (decimal_radix * next.digits) +
                    (decimal_power(1 + next.births) * U(cell.sum - cell.low)),
                unsigned(cell.left),
                next.births,
            };
        }
    } else {
        const int next_center = born ? high - 1 : center;
        out = all[height - 1][(U(child) * hinge_choices) + U(next_center + 1)];
    }
    out.ports = (out.ports << 1U) | unsigned(branch);
    out.births += unsigned(born);
    return out;
}
inline std::vector<Hinges> compile_hinges(const std::vector<Level> &levels,
                                          const std::vector<Cells> &cells,
                                          Budget &budget, Work &work) {
    budget.take(hinge_choices * sizeof(Hinge));
    std::vector<Hinges> all;
    all.emplace_back(hinge_choices);
    for (int center_digit = 0; center_digit < decimal_radix; ++center_digit) {
        all[0][std::size_t(center_digit) + 1].digits = U(center_digit);
    }
    for (std::size_t height = 1; height < levels.size(); ++height) {
        const auto &lv = levels[height];
        const auto &prev = levels[height - 1];
        budget.take(
            checked_product(lv.nodes.size(), hinge_choices * sizeof(Hinge)));
        Hinges table(lv.nodes.size() * hinge_choices);
        for (I node_index = 0; node_index < lv.nodes.size(); ++node_index) {
            const int reverse_carry = int(lv.edge(node_index, 0) & 1U);
            require(reverse_carry == int(lv.edge(node_index, 1) & 1U),
                    "acausal hinge response");
            for (int center_digit = -1; center_digit < decimal_radix;
                 ++center_digit) {
                const Hinge out = compile_hinge(
                    {lv, prev, all, cells, height, node_index, reverse_carry},
                    center_digit);
                table[(U(node_index) * hinge_choices) + U(center_digit + 1)] =
                    out;
                ++work.hinge_cells;
            }
        }
        all.push_back(std::move(table));
    }
    return all;
}

struct BlockShape {
    int height;
    int width;
};
struct BlockTable {
    int h, b;
    U radix = 1, decimal = 1, ports;
    std::vector<I> join;
    unsigned sum_bits, growth_bits, low_shift;
    U sum_mask, growth_mask;
    bool compact;
    std::vector<I> emit32;
    std::vector<U> emit64;
    BlockTable(const Level &lv, const Cells &cells, BlockShape shape,
               Budget &budget, Work &work)
        : h(shape.height), b(shape.width), ports(U(1) << unsigned(h)) {
        for (int index = 0; index < b; ++index) {
            radix *= pair_radix;
            decimal *= decimal_radix;
        }
        U pairs = checked_product(lv.nodes.size(), radix);
        U count = checked_product(pairs, ports);
        sum_bits = unsigned(std::bit_width(radix - 1));
        growth_bits = unsigned(std::bit_width(U(h)));
        sum_mask = bitplane_word::ones(sum_bits);
        growth_mask = bitplane_word::ones(growth_bits);
        low_shift = unsigned(h) + growth_bits + sum_bits;
        compact = low_shift + unsigned(std::bit_width(decimal - 1)) <=
                  packed_word_bits_i;
        budget.take(checked_product(pairs, sizeof(I)) +
                    checked_product(count, compact ? sizeof(I) : sizeof(U)));
        join.resize(pairs);
        if (compact) {
            emit32.resize(count);
        } else {
            emit64.resize(count);
        }
        std::array<int, MAX_BLOCK> sums{};
        std::array<I, MAX_BLOCK> pre{};
        for (I state_index = 0; state_index < lv.nodes.size(); ++state_index) {
            for (U code = 0; code < radix; ++code) {
                U address = (U(state_index) * radix) + code;
                U remaining = code;
                I current_state = state_index;
                for (int index = 0; index < b; ++index) {
                    sums[std::size_t(index)] = int(remaining % pair_radix_u);
                    remaining /= pair_radix;
                    pre[std::size_t(index)] = current_state;
                    current_state =
                        lv.append[current_state]
                                 [std::size_t(sums[std::size_t(index)])];
                }
                join[address] = current_state;
                compile_ports(cells, address, sums, pre, work);
            }
        }
    }
    void compile_ports(const Cells &cells, U address,
                       const std::array<int, MAX_BLOCK> &sums,
                       const std::array<I, MAX_BLOCK> &pre, Work &work) {
        for (U right = 0; right < ports; ++right) {
            U return_ports = right;
            U sum = 0;
            U low = 0;
            U births = 0;
            for (int index = b - 1; index >= 0; --index) {
                Cell cell = unpack_cell(
                    cells[(((U(pre[std::size_t(index)]) * pair_radix) +
                            U(sums[std::size_t(index)])) *
                           ports) +
                          return_ports]);
                return_ports = U(cell.left);
                sum = (sum * pair_radix) + U(cell.sum);
                low = (low * decimal_radix) + U(cell.low);
                if (index == b - 1) {
                    births = U(cell.growth);
                } else {
                    require(births == U(cell.growth),
                            "inconsistent compiled birth count");
                }
            }
            // Fixed-word endpoint and separator, not a history of rows.
            U value = return_ports | (births << unsigned(h)) |
                      (sum << (unsigned(h) + growth_bits)) | (low << low_shift);
            if (compact) {
                emit32[(address * ports) + right] = I(value);
            } else {
                emit64[(address * ports) + right] = value;
            }
            ++work.block_cells;
        }
    }

    int run(std::vector<I> &state, std::vector<I> &low,
            std::vector<U> &addresses, Work &work, bool emit_digits) const {
        addresses.resize(state.size());
        I current_state = 0;
        for (std::size_t index = 0; index < state.size(); ++index) {
            U address = (U(current_state) * radix) + state[index];
            addresses[index] = address;
            current_state = join[address];
        }
        U return_ports = 0;
        int birth = -1;
        if (emit_digits) {
            low.resize(state.size());
        }
        for (std::size_t index = state.size(); index-- > 0;) {
            U address = (addresses[index] * ports) + return_ports;
            U value = compact ? emit32[address] : emit64[address];
            return_ports = value & (ports - 1);
            int growth = int((value >> unsigned(h)) & growth_mask);
            if (birth == -1) {
                birth = growth;
            } else {
                require(birth == growth, "inconsistent physical birth count");
            }
            state[index] = I((value >> (unsigned(h) + growth_bits)) & sum_mask);
            if (emit_digits) {
                low[index] = I(value >> low_shift);
            }
        }
        require(std::popcount(return_ports) == birth,
                "outer birth port mismatch");
        work.joins += state.size();
        work.pulls += state.size();
        ++work.bands;
        work.births += U(birth);
        return birth;
    }
};

// Fully compared ordered response rows are safe to share, while every
// receiving q remains authenticated on the physical pull.
// A two-column response retains both the exact intermediate state and the
// successor. Only identical complete ordered rows share an action.
struct PairJoinBank {
    static constexpr U min_columns = U(1) << 18U;
    static constexpr U sum_pairs = U(19) * 19U;
    static constexpr U max_rows = U(1) << 7U;
    static constexpr U max_states = U(1) << 9U;
    std::vector<I> joins, row_ids;
    bool attempted = false;

    void admit(const Level &level, Budget &budget, Work &work) {
        attempted = true;
        const auto &rows = level.append;
        const U row_cost = U(rows.size()) * sizeof(I) * 2U;
        const U worst = row_cost + (max_rows * sum_pairs * sizeof(I));
        if (rows.size() > max_states || worst > budget.cap - budget.held) {
            return;
        }
        budget.take(row_cost);
        {
            std::vector<I> representatives;
            representatives.reserve(rows.size());
            row_ids.reserve(rows.size());
            for (I state_index = 0; state_index < rows.size(); ++state_index) {
                I ordinal = 0;
                for (; ordinal < representatives.size(); ++ordinal) {
                    ++work.join_bank_row_compares;
                    if (rows[state_index] == rows[representatives[ordinal]]) {
                        break;
                    }
                }
                if (ordinal == representatives.size()) {
                    representatives.push_back(state_index);
                }
                row_ids.push_back(ordinal);
            }
            if (representatives.size() <= max_rows) {
                const U slots = U(representatives.size()) * sum_pairs;
                budget.take(slots * sizeof(I));
                joins.resize(slots);
                work.join_bank_slots = joins.size();
            }
        }
        if (joins.empty()) {
            std::vector<I>().swap(row_ids);
            budget.release(row_cost);
        }
        work.peak_table_bytes = budget.peak;
    }
};

struct PairJoinResponse {
    I middle, end, row;
};

constexpr I pack_pair_join(PairJoinResponse value) {
    return 1U + (value.middle | (value.end << join_end_shift) |
                 (value.row << join_row_shift));
}

constexpr PairJoinResponse unpack_pair_join(I value) {
    --value;
    return {
        value & join_mask,
        (value >> join_end_shift) & join_mask,
        value >> join_row_shift,
    };
}

// Folded width-one bands do not allocate the reflected second half.
inline Hinge run_folded(const Level &level, const Cells &cells, unsigned height,
                        std::vector<I> &state, int center, const Hinges &hinges,
                        std::vector<U> &addresses, Work &work,
                        std::vector<I> &joins, const std::vector<I> &row_ids,
                        unsigned *width_clock = nullptr) {
    addresses.resize(state.size());
    I current_state = 0;
    std::size_t index = 0;
    I row = joins.empty() ? 0U : row_ids[0];
    while (!joins.empty() && index + 1U < state.size()) {
        const I first = state[index];
        const I second = state[index + 1U];
        const U key =
            (U(row) * PairJoinBank::sum_pairs) + (U(first) * 19U) + second;
        ++work.join_bank_probes;
        I value = joins[key];
        if (value == 0U) {
            ++work.join_bank_builds;
            const I middle = level.append[current_state][first];
            const I end = level.append[middle][second];
            value = pack_pair_join({middle, end, row_ids[end]});
            joins[key] = value;
        }
        const PairJoinResponse response = unpack_pair_join(value);
        addresses[index] = (U(current_state) * pair_radix_u) + first;
        addresses[index + 1U] = (U(response.middle) * pair_radix_u) + second;
        current_state = response.end;
        row = response.row;
        index += 2;
    }
    for (; index < state.size(); ++index) {
        addresses[index] = (U(current_state) * pair_radix_u) + state[index];
        current_state = level.append[current_state][state[index]];
    }
    work.joins += state.size();
    const Hinge result = hinges[(U(current_state) * 11) + U(center + 1)];
    U return_ports = result.ports;
    const U ports = U(1) << height;
    for (std::size_t column = state.size(); column-- > 0;) {
        const Cell response =
            unpack_cell(cells[(addresses[column] * ports) + return_ports]);
        return_ports = U(response.left);
        require(unsigned(response.growth) == result.births,
                "inconsistent folded birth count");
        state[column] = I(response.sum);
    }
    require(unsigned(std::popcount(return_ports)) == result.births,
            "outer birth port mismatch");
    // compile_cells places the first chronological carry in bit zero. At the
    // physical outer boundary those carry bits are the ordered width births.
    if (width_clock != nullptr) {
        *width_clock = unsigned(return_ports);
    }
    work.pulls += state.size();
    ++work.bands;
    work.births += result.births;
    return result;
}
} // namespace
} // namespace causal_add

#endif // NUMBER_COMPILER_CAUSAL_ADD_CORE_INTERNAL_HPP
