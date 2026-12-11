#include "causal_add.hpp"
#include "../native_common/bitplane_word.hpp"
#include "joint_slab.hpp"
#include "pair_half_kick.hpp"
#include "q19_border_frontier.hpp"
#include "q19_border_leaves.hpp"
#include "q19_four_tile.hpp"
#include "q19_guard98.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <limits>
#include <stdexcept>
#include <string_view>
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
using Row = std::array<I, 19>;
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
std::vector<Level> compile_levels(int height, Budget &budget, Work &work) {
    std::vector<Level> levels(1);
    levels[0].nodes = {0};
    levels[0].append = {Row{}};
    for (int depth = 1; depth <= height; ++depth) {
        const auto &prev = levels.back();
        Level current;
        current.shift = unsigned(5 + std::bit_width(U(prev.nodes.size() - 1)));
        require(current.shift <= 32, "causal response key overflow");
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
            for (int pair_sum = 0; pair_sum < 19; ++pair_sum) {
                U result = 0;
                for (int branch = 0; branch < 2; ++branch) {
                    U old = (key >> (current.shift *
                                     unsigned(carry(pair_sum, branch)))) &
                            current.mask;
                    int output = int(old & 31U), reverse_carry = output % 2,
                        high = output / 2;
                    int forward_digit = phase::digit(pair_sum, branch),
                        low = phase::digit(pair_sum, reverse_carry);
                    int successor =
                        low + ((high != 0) ? high - 1 : forward_digit);
                    I child = prev.append[old >> 5U][std::size_t(successor)];
                    int symbol = carry(pair_sum, reverse_carry) +
                                 (2 * ((high != 0) ? 1 + forward_digit : 0));
                    result |= ((U(child) * 32) + U(symbol))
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
    return I(cell.sum) | (I(cell.low) << 5U) | (I(cell.left) << 9U) |
           (I(cell.growth) << 17U);
}
Cell unpack_cell(I packed) {
    return {
        int(packed & 31U),
        int((packed >> 5U) & 15U),
        int((packed >> 9U) & 255U),
        int(packed >> 17U),
    };
}
using Cells = std::vector<I>;
// Bottom-up temporal composition of one-column pullback responses.
// Each table cell is computed once from a smaller canonical action, not
// from an actual source occurrence or a loop through its temporal rows.
std::vector<Cells> compile_cells(const std::vector<Level> &levels,
                                 Budget &budget, Work &work) {
    std::vector<Cells> all(1);
    for (int height = 1; height < int(levels.size()); ++height) {
        U ports = U(1) << unsigned(height);
        U size = checked_product(
            checked_product(levels[std::size_t(height)].nodes.size(), 19),
            ports);
        budget.take(checked_product(size, sizeof(I)));
        Cells cells(size);
        for (I node_index = 0;
             node_index < levels[std::size_t(height)].nodes.size();
             ++node_index) {
            for (int pair_sum = 0; pair_sum < 19; ++pair_sum) {
                for (U inlet_bits = 0; inlet_bits < ports; ++inlet_bits) {
                    int branch = int(inlet_bits & 1U),
                        left = carry(pair_sum, branch);
                    U edge = levels[std::size_t(height)].edge(node_index, left);
                    int reverse_carry = int(edge & 1U),
                        high = int((edge & 31U) >> 1U);
                    int low = phase::digit(pair_sum, reverse_carry),
                        next = low + ((high != 0)
                                          ? high - 1
                                          : phase::digit(pair_sum, branch));
                    Cell cell = {next, low, left, int(high != 0)};
                    if (height > 1) {
                        U addr =
                            ((((edge >> 5U) * 19) + U(next)) * (ports >> 1U)) +
                            (inlet_bits >> 1U);
                        cell = unpack_cell(all[std::size_t(height - 1)][addr]);
                        cell.left =
                            int((unsigned(cell.left) << 1U) | unsigned(left));
                        cell.growth += int(high != 0);
                    }
                    cells[(((U(node_index) * 19) + U(pair_sum)) * ports) +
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
        result *= 10;
    }
    return result;
}
std::vector<Hinges> compile_hinges(const std::vector<Level> &levels,
                                   const std::vector<Cells> &cells,
                                   Budget &budget, Work &work) {
    budget.take(11 * sizeof(Hinge));
    std::vector<Hinges> all;
    all.emplace_back(11);
    for (int center_digit = 0; center_digit < 10; ++center_digit) {
        all[0][std::size_t(center_digit) + 1].digits = U(center_digit);
    }
    for (std::size_t height = 1; height < levels.size(); ++height) {
        const auto &lv = levels[height];
        const auto &prev = levels[height - 1];
        budget.take(checked_product(lv.nodes.size(), 11 * sizeof(Hinge)));
        Hinges table(lv.nodes.size() * 11);
        for (I node_index = 0; node_index < lv.nodes.size(); ++node_index) {
            const int reverse_carry = int(lv.edge(node_index, 0) & 1U);
            require(reverse_carry == int(lv.edge(node_index, 1) & 1U),
                    "acausal hinge response");
            for (int center_digit = -1; center_digit < 10; ++center_digit) {
                const int branch =
                    center_digit < 0 ? reverse_carry : int(center_digit >= 5);
                const U edge = lv.edge(node_index, branch);
                const I child = I(edge >> 5U);
                const int high = int((edge & 31U) >> 1U);
                const bool born = high != 0;
                const int center =
                    center_digit < 0
                        ? -1
                        : ((2 * center_digit) + reverse_carry) % 10;
                Hinge out;
                if (born && center_digit >= 0) {
                    const int outer_digit = high - 1,
                              sum = center + outer_digit;
                    if (height == 1) {
                        out.digits = U(center) + (10 * U(outer_digit));
                    } else {
                        const auto &next =
                            all[height - 1]
                               [U(prev.append[child][std::size_t(sum)]) * 11];
                        const Cell cell = unpack_cell(
                            cells[height - 1][(((U(child) * 19) + U(sum)) *
                                               (U(1) << (height - 1))) +
                                              next.ports]);
                        require(cell.growth == int(next.births),
                                "hinge pullback width mismatch");
                        require(cell.sum >= cell.low &&
                                    cell.sum - cell.low <= 9,
                                "invalid hinge digit");
                        out = {
                            U(cell.low) + (10 * next.digits) +
                                (decimal_power(1 + next.births) *
                                 U(cell.sum - cell.low)),
                            unsigned(cell.left),
                            next.births,
                        };
                    }
                } else {
                    const int next_center = born ? high - 1 : center;
                    out = all[height - 1][(U(child) * 11) + U(next_center + 1)];
                }
                out.ports = (out.ports << 1U) | unsigned(branch);
                out.births += unsigned(born);
                table[(U(node_index) * 11) + U(center_digit + 1)] = out;
                ++work.hinge_cells;
            }
        }
        all.push_back(std::move(table));
    }
    return all;
}

struct BlockTable {
    int h, b;
    U radix = 1, decimal = 1, ports;
    std::vector<I> join;
    unsigned sum_bits, growth_bits, low_shift;
    U sum_mask, growth_mask;
    bool compact;
    std::vector<I> emit32;
    std::vector<U> emit64;
    BlockTable(const Level &lv, const Cells &cells, int height, int block,
               Budget &budget, Work &work)
        : h(height), b(block), ports(U(1) << unsigned(h)) {
        for (int index = 0; index < b; ++index) {
            radix *= 19;
            decimal *= 10;
        }
        U pairs = checked_product(lv.nodes.size(), radix);
        U count = checked_product(pairs, ports);
        sum_bits = unsigned(std::bit_width(radix - 1));
        growth_bits = unsigned(std::bit_width(U(h)));
        sum_mask = bitplane_word::ones(sum_bits);
        growth_mask = bitplane_word::ones(growth_bits);
        low_shift = unsigned(h) + growth_bits + sum_bits;
        compact = low_shift + unsigned(std::bit_width(decimal - 1)) <= 32;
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
                U address = (U(state_index) * radix) + code, remaining = code;
                I current_state = state_index;
                for (int index = 0; index < b; ++index) {
                    sums[std::size_t(index)] = int(remaining % 19U);
                    remaining /= 19;
                    pre[std::size_t(index)] = current_state;
                    current_state =
                        lv.append[current_state]
                                 [std::size_t(sums[std::size_t(index)])];
                }
                join[address] = current_state;
                for (U right = 0; right < ports; ++right) {
                    U return_ports = right, sum = 0, low = 0, births = 0;
                    for (int index = b - 1; index >= 0; --index) {
                        Cell cell = unpack_cell(
                            cells[(((U(pre[std::size_t(index)]) * 19) +
                                    U(sums[std::size_t(index)])) *
                                   ports) +
                                  return_ports]);
                        return_ports = U(cell.left);
                        sum = (sum * 19) + U(cell.sum);
                        low = (low * 10) + U(cell.low);
                        if (index == b - 1) {
                            births = U(cell.growth);
                        } else {
                            require(births == U(cell.growth),
                                    "inconsistent compiled birth count");
                        }
                    }
                    // Fixed-word endpoint and separator, not a history of rows.
                    U value = return_ports | (births << unsigned(h)) |
                              (sum << (unsigned(h) + growth_bits)) |
                              (low << low_shift);
                    if (compact) {
                        emit32[(address * ports) + right] = I(value);
                    } else {
                        emit64[(address * ports) + right] = value;
                    }
                    ++work.block_cells;
                }
            }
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
    return 1U + (value.middle | (value.end << 9U) | (value.row << 18U));
}

constexpr PairJoinResponse unpack_pair_join(I value) {
    --value;
    return {value & 511U, (value >> 9U) & 511U, value >> 18U};
}

// Folded width-one bands do not allocate the reflected second half.
Hinge run_folded(const Level &level, const Cells &cells, unsigned height,
                 std::vector<I> &state, int center, const Hinges &hinges,
                 std::vector<U> &addresses, Work &work, std::vector<I> &joins,
                 const std::vector<I> &row_ids,
                 unsigned *width_clock = nullptr) {
    addresses.resize(state.size());
    I current_state = 0;
    std::size_t index = 0;
    I row = joins.empty() ? 0U : row_ids[0];
    while (!joins.empty() && index + 1U < state.size()) {
        const I first = state[index], second = state[index + 1U];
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
        addresses[index] = (U(current_state) * 19U) + first;
        addresses[index + 1U] = (U(response.middle) * 19U) + second;
        current_state = response.end;
        row = response.row;
        index += 2;
    }
    for (; index < state.size(); ++index) {
        addresses[index] = (U(current_state) * 19U) + state[index];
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

Result advance(const Word &source, U steps, int height, int block_width, U cap,
               bool emit_digits) {
    require(!source.empty() && source.size() <= 100000000 && steps <= 100000000,
            "invalid causal field extent");
    require(height >= 1 && height <= MAX_HEIGHT && block_width >= 1 &&
                block_width <= MAX_BLOCK,
            "invalid causal table shape");
    for (std::size_t index = 0; index < source.size(); ++index) {
        require(source[index] < 19 &&
                    source[index] == source[source.size() - 1 - index],
                "invalid symmetric pair field");
    }
    require(source.size() % 2 == 0 || source[source.size() / 2] % 2 == 0,
            "odd center coefficient");
    require(source.size() == 1 || source.front() != 0,
            "noncanonical zero exterior");
    Result result;
    result.pairs = source;
    if ((steps == 0U) || (source.size() == 1 && source[0] == 0)) {
        if (emit_digits && source.size() == 1 && source[0] == 0) {
            result.digits.push_back('0');
        }
        return result;
    }
    height = int(std::min<U>(U(height), steps));
    Budget budget{cap};
    auto levels = compile_levels(height, budget, result.work);
    auto cells = compile_cells(levels, budget, result.work);
    // Only the complete band and possible remainder table are needed.
    BlockTable main(levels[std::size_t(height)], cells[std::size_t(height)],
                    height, block_width, budget, result.work);
    int remainder = int(steps % U(height));
    std::vector<BlockTable> tail;
    if (remainder != 0) {
        tail.emplace_back(levels[std::size_t(remainder)],
                          cells[std::size_t(remainder)], remainder, block_width,
                          budget, result.work);
    }
    result.work.peak_table_bytes =
        std::max(result.work.peak_table_bytes, budget.peak);
    std::size_t width = source.size();
    std::vector<I> state(
        (width + std::size_t(block_width) - 1) / std::size_t(block_width), 0),
        low;
    for (std::size_t index = 0; index < state.size(); ++index) {
        I code = 0;
        for (int digit_offset = block_width - 1; digit_offset >= 0;
             --digit_offset) {
            std::size_t source_position =
                (index * std::size_t(block_width)) + std::size_t(digit_offset);
            code = (code * 19) +
                   (source_position < width ? source[source_position] : 0);
        }
        state[index] = code;
    }
    std::vector<U> addresses;
    for (U done = 0; done < steps;) {
        const auto &table = steps - done >= U(height) ? main : tail.front();
        // Active width only, with causal zero padding for possible births.
        state.resize(
            (width + std::size_t(table.h) + std::size_t(block_width) - 1) /
                std::size_t(block_width),
            0);
        width +=
            std::size_t(table.run(state, low, addresses, result.work,
                                  emit_digits && done + U(table.h) == steps));
        done += U(table.h);
        state.resize((width + std::size_t(block_width) - 1) /
                     std::size_t(block_width));
    }
    result.pairs.resize(width);
    if (emit_digits) {
        result.digits.assign(width, '0');
    }
    for (std::size_t index = 0; index < state.size(); ++index) {
        I code = state[index], digit = emit_digits ? low[index] : 0;
        for (int digit_offset = 0; digit_offset < block_width; ++digit_offset) {
            std::size_t source_position =
                (index * std::size_t(block_width)) + std::size_t(digit_offset);
            if (source_position < width) {
                result.pairs[source_position] = static_cast<Byte>(code % 19);
                if (emit_digits) {
                    result.digits[width - 1 - source_position] =
                        char('0' + (digit % 10));
                }
            } else {
                {
                    require(code % 19 == 0 && digit % 10 == 0,
                            "nonzero padding at endpoint");
                }
            }
            code /= 19;
            digit /= 10;
        }
    }
    require(!emit_digits || result.digits[0] != '0',
            "noncanonical endpoint width");
    require(result.pairs.front() > 0 &&
                std::equal(result.pairs.begin(), result.pairs.end(),
                           result.pairs.rbegin()),
            "invalid endpoint symmetry");
    require(width % 2 == 0 || result.pairs[width / 2] % 2 == 0,
            "invalid endpoint center");
    return result;
}
FoldedResult advance_folded(const Word &half, int center, U steps, U cap,
                            bool joint_enabled, bool track_width) {
    require(center >= -1 && center <= 9 && (!half.empty() || center >= 0) &&
                half.size() <= 50000000 && steps <= 65536,
            "invalid folded causal extent");
    for (Byte value : half) {
        require(value < 19, "invalid pair coefficient");
    }
    require(half.empty() || half.front() != 0, "noncanonical zero exterior");
    FoldedResult result;
    if (steps == 0 || (half.empty() && center == 0)) {
        result.pairs = half;
        result.center = center;
        result.work.input_width_sum = track_width ? steps : 0;
        return result;
    }
    std::vector<I> state(half.begin(), half.end());
    std::size_t count = half.size();
    std::size_t width = (2 * count) + unsigned(center >= 0);
    U done = 0;
    joint::Work joint_work;
    q19_tile::Work tile_work;
    bool skip_packed_once = false;
    const char *border_setting =
        std::getenv("NUMBER_COMPILER_Q19_BORDER_MACRO");
    const bool border_enabled =
        border_setting != nullptr &&
        (std::string_view(border_setting) == "1" ||
         std::string_view(border_setting) == "all-repeats");
    const char *marker_setting =
        std::getenv("NUMBER_COMPILER_Q19_BIRTH_MARKER");
    const bool marker_enabled =
        marker_setting != nullptr && std::string_view(marker_setting) == "1";
    const bool border_audit = border_setting != nullptr &&
                              std::string_view(border_setting) == "all-repeats";
    std::size_t next_probe = border_audit ? 128U : 4096U;

    const auto charge_width = [&result, track_width](U initial_width,
                                                     unsigned clock,
                                                     unsigned height) {
        if (!track_width) {
            return;
        }
        require(height >= 1U && height <= 4U && (clock >> height) == 0U,
                "invalid physical width clock");
        U visits = U(height) * initial_width;
        for (unsigned tick = 0; tick < height; ++tick) {
            visits += U((clock >> tick) & 1U) * U(height - tick - 1U);
        }
        result.work.input_width_sum += visits;
    };
    const auto run_packed_tiles = [&](q19_tile::Field &packed,
                                      int issued_clock) {
        bool admitted = false;
        while (steps - done >= 4U) {
            q19_tile::Field next(0);
            int clock = 0;
            const bool valid = q19_tile::four(
                packed, next, tile_work, issued_clock, border_enabled,
                marker_enabled, track_width ? &clock : nullptr);
            issued_clock = -1;
            const U bytes = U(packed.words.capacity() + next.words.capacity()) *
                            sizeof(q19_tile::Planes);
            tile_work.peak_bytes = std::max(tile_work.peak_bytes, bytes);
            if (!valid) {
                break;
            }
            charge_width(packed.width, unsigned(clock), 4);
            admitted = true;
            result.work.births += next.width - packed.width;
            ++result.work.bands;
            done += 4U;
            packed = std::move(next);
            if (border_enabled && packed.width / 2U >= next_probe) {
                break;
            }
        }
        return admitted;
    };
    // The opt-in joint source enters one packed scheduler only when the
    // protected slab could be admitted. Its source-bound hit is evaluated
    // before opening the independent tile action on the same field.
    unsigned first_joint_clock = 0;
    if (joint_enabled && steps >= 4U && count >= 64U && state.front() >= 9U &&
        joint::apply(state, center, joint_work,
                     track_width ? &first_joint_clock : nullptr)) {
        const U source_width = width;
        width = U(2U * state.size()) + U(center >= 0);
        if (track_width) {
            require(width == source_width + static_cast<U>(std::popcount(
                                                first_joint_clock)),
                    "joint width clock disagrees with endpoint");
        }
        charge_width(source_width, first_joint_clock, 4);
        done = 4U;
        count = state.size();
        if (steps - done >= 4U) {
            auto packed = q19_tile::pack(width, state, center, tile_work);
            // A four-tick joint band adds at most four physical digits.
            while (steps - done >= 4U) {
                const U output_words =
                    U(((packed.width + 5U) / 2U) + 63U) / 64U;
                tile_work.peak_bytes =
                    std::max(tile_work.peak_bytes,
                             (U(packed.words.capacity()) + output_words) *
                                 sizeof(q19_tile::Planes));
                const U previous_width = packed.width;
                unsigned clock = 0;
                if (!joint::apply(packed, center, joint_work,
                                  track_width ? &clock : nullptr)) {
                    break;
                }
                if (track_width) {
                    require(packed.width ==
                                previous_width +
                                    static_cast<U>(std::popcount(clock)),
                            "joint width clock disagrees with endpoint");
                }
                charge_width(previous_width, clock, 4);
                done += 4U;
            }
            // The first joint refusal ends this source's joint run. The exact
            // tile receiver can continue from its retained complete packed
            // field.
            run_packed_tiles(packed, -1);
            skip_packed_once = steps - done >= 4U;
            width = packed.width;
            count = width / 2U;
            state.resize(count);
            for (std::size_t index = 0; index < count; ++index) {
                state[index] = packed.get(index);
            }
            center = -1;
            if ((width & 1U) != 0U) {
                const unsigned middle = packed.get(count);
                require(middle <= 18U && (middle & 1U) == 0U,
                        "invalid packed center");
                center = int(middle / 2U);
            }
            tile_work.converted_pairs += count;
        }
    }
    result.work.joint_bands = joint_work.bands;
    result.work.joint_columns = joint_work.columns;
    result.work.joint_probes = joint_work.probes;
    result.work.joint_collar_cells = joint_work.collar_cells;
    result.work.joint_clock_13 = joint_work.clock_13;
    result.work.joint_clock_7 = joint_work.clock_7;
    result.work.joint_clock_two_births = joint_work.clock_two_births;
    result.work.joint_clock_one_birth = joint_work.clock_one_birth;
    result.work.births += joint_work.births;
    result.work.bands += joint_work.bands;
    if (done < steps) {
        const int height = int(std::min<U>(2, steps - done));
        Budget budget{cap};
        std::vector<Level> levels;
        std::vector<Cells> cells;
        std::vector<Hinges> hinges;
        PairJoinBank bank;
        result.work.peak_table_bytes =
            std::max(result.work.peak_table_bytes, budget.peak);
        std::vector<U> addresses;
        std::vector<I> empty_joins;
        for (; done < steps;) {
            if (border_enabled && state.size() >= next_probe) {
                next_probe = std::bit_ceil(state.size() + 1);
                border::Work bw;
                const auto read = [&state](std::size_t index) {
                    return state[index];
                };
                // Count source admission reads (including rejected probes).
                // The guard must inspect actual source symbols, not just
                // the shape of a repeated digit word.
                const unsigned period = border_audit
                                            ? 0U
                                            : border::uniformizing(
                                                  [&](std::size_t index) {
                                                      ++bw.admission_columns;
                                                      return read(index);
                                                  },
                                                  state.size());
                const bool eligible = border_audit || period != 0;
                try {
                    if (!eligible) {
                        throw border::Refused{};
                    }
                    border::Bank frontier(cap - budget.held, bw, center);
                    bool admitted;
                    if (period != 0U) {
                        frontier.admit_period(read, state.size(), period);
                        admitted = true;
                    } else {
                        admitted = frontier.admit(read, state.size());
                    }
                    if (admitted) {
                        try {
                            while (done + bw.steps < steps) {
                                const auto prior_births = bw.births;
                                const auto prior_width = width + prior_births;
                                try {
                                    frontier.step();
                                } catch (const border::Refused &) {
                                    // One live-root reclamation, followed by
                                    // a retry of this exact pending action.
                                    // If it still cannot fit, use the existing
                                    // exact fallback from the committed root.
                                    frontier.reclaim();
                                    frontier.step();
                                }
                                charge_width(prior_width,
                                             unsigned(bw.births - prior_births),
                                             1);
                            }
                        } catch (const border::Refused &) {
                            // The last committed root remains exact. Release
                            // the request-local bank before opening fallback.
                            next_probe =
                                std::numeric_limits<std::size_t>::max();
                        }
                        if (bw.steps != 0U) {
                            state.clear();
                            frontier.output([&state](unsigned coefficient) {
                                state.push_back(I(coefficient));
                            });
                            center = frontier.center;
                            count = state.size();
                            width = (2 * count) + unsigned(center >= 0);
                            done += bw.steps;
                            result.work.births += bw.births;
                            result.work.bands += bw.steps;
                        }
                    }
                } catch (const border::Refused &) {
                    if (eligible) {
                        next_probe = std::numeric_limits<std::size_t>::max();
                    }
                }
                ++result.work.frontier_probes;
                result.work.frontier_steps += bw.steps;
                result.work.frontier_hits += bw.hits;
                result.work.frontier_joins += bw.joins;
                result.work.frontier_leaves += bw.leaves;
                result.work.frontier_skipped_columns += bw.skipped_columns;
                result.work.frontier_nodes += bw.nodes;
                result.work.frontier_admission_columns += bw.admission_columns;
                result.work.frontier_reclaims += bw.reclaims;
                result.work.frontier_marker_runs += bw.marker_runs;
                result.work.frontier_peak_bytes =
                    std::max(result.work.frontier_peak_bytes, bw.peak_bytes);
                result.work.peak_table_bytes = std::max(
                    result.work.peak_table_bytes, budget.held + bw.peak_bytes);
                if (done == steps) {
                    break;
                }
            }
            const bool enough =
                !skip_packed_once && width >= 64U && steps - done >= 4U;
            skip_packed_once = false;
            const int issued_clock =
                enough
                    ? q19_tile::issue_clock(
                          [&state](std::size_t index) { return state[index]; },
                          tile_work)
                    : -1;
            if (enough && issued_clock < 0) {
                ++tile_work.attempts;
                ++tile_work.refused;
            }
            if (issued_clock >= 0) {
                auto packed = q19_tile::pack(width, state, center, tile_work);
                const bool admitted = run_packed_tiles(packed, issued_clock);
                if (admitted) {
                    width = packed.width;
                    count = width / 2U;
                    state.resize(count);
                    for (std::size_t index = 0; index < count; ++index) {
                        state[index] = packed.get(index);
                        require(state[index] <= 18U, "invalid packed pair sum");
                    }
                    center = -1;
                    if ((width & 1U) != 0U) {
                        const unsigned middle = packed.get(count);
                        require(middle <= 18U && (middle & 1U) == 0U,
                                "invalid packed center");
                        center = int(middle / 2U);
                    }
                    tile_work.converted_pairs += count;
                    if (done == steps) {
                        break;
                    }
                }
            }
            if (levels.empty()) {
                levels = compile_levels(height, budget, result.work);
                cells = compile_cells(levels, budget, result.work);
                hinges = compile_hinges(levels, cells, budget, result.work);
                result.work.peak_table_bytes =
                    std::max(result.work.peak_table_bytes, budget.peak);
            }
            const int action_height = int(std::min<U>(U(height), steps - done));
            if (!bank.attempted && action_height == 2 &&
                ((steps - done) / 2U) * state.size() >=
                    PairJoinBank::min_columns) {
                bank.admit(levels[std::size_t(height)], budget, result.work);
            }
            const auto &hinge = hinges[std::size_t(action_height)];
            unsigned clock = 0;
            const Hinge close = run_folded(
                levels[std::size_t(action_height)],
                cells[std::size_t(action_height)], unsigned(action_height),
                state, center, hinge, addresses, result.work,
                action_height == height ? bank.joins : empty_joins,
                bank.row_ids, track_width ? &clock : nullptr);
            charge_width(width, clock, unsigned(action_height));
            const unsigned inner = unsigned(center >= 0) + close.births;
            U digits = close.digits;
            width += close.births;
            const std::size_t next_count = width / 2;
            state.resize(next_count, 0);
            U scale = (inner != 0U) ? decimal_power(inner - 1) : 1;
            for (unsigned pair_index = 0; pair_index < inner / 2;
                 ++pair_index) {
                const int lower_digit = int(digits % 10),
                          upper_digit = int(digits / scale);
                state[count++] = I(lower_digit + upper_digit);
                digits = (digits % scale) / 10;
                scale /= 100;
            }
            center = ((inner % 2) != 0U) ? int(digits) : -1;
            require(count == next_count && center < 10,
                    "invalid moving center endpoint");
            done += U(action_height);
        }
    }
    result.work.tile_attempts = tile_work.attempts;
    result.work.tile_actions = tile_work.actions;
    result.work.tile_cores = tile_work.tiles;
    result.work.tile_refusals = tile_work.refused;
    result.work.tile_converted_pairs = tile_work.converted_pairs;
    result.work.tile_peak_bytes = tile_work.peak_bytes;
    result.work.tile_edge_clocks = tile_work.edge_clocks;
    result.work.tile_macro_spans = tile_work.macro_spans;
    result.work.tile_macro_cores = tile_work.macro_cores;
    result.work.tile_macro_source_words = tile_work.macro_source_words;
    result.work.tile_marker_spans = tile_work.marker_spans;
    result.work.tile_marker_cores = tile_work.marker_cores;
    result.pairs.assign(state.begin(), state.end());
    result.center = center;
    require(result.pairs.empty() ? center >= 0 : result.pairs.front() > 0,
            "invalid endpoint exterior");
    return result;
}
GuardResult guard98(const Word &interior, int returns, bool endpoint, U cap) {
    require(!interior.empty() && returns >= 0 && returns <= 512,
            "invalid guarded return extent");
    for (Byte sum : interior) {
        require(sum < 19, "invalid guard source coefficient");
    }
    guard98_detail::Guard compiler(2 * returns, endpoint, cap);
    return compiler.query(interior, 2 * returns);
}
} // namespace causal_add
