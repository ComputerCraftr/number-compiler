#ifndef NUMBER_COMPILER_NATIVE_WIDE_LAURENT_HPP
#define NUMBER_COMPILER_NATIVE_WIDE_LAURENT_HPP
#include "../native_common/bitplane_word.hpp"
#include "causal_add.hpp"
#include "wide_moore.hpp"
#include <algorithm>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <vector>

// Fixed two-tick causal bands. Each spatial tile is a whole word of byte
// lanes (z=256), not a dense 19^b lookup. Corrections are exact modulo z^8;
// reconstructed endpoint lanes are in [0,18].
namespace causal_add::wide {
using U = std::uint64_t;
constexpr int kByteWidth = 8;
constexpr unsigned kByteShift = 8U;
constexpr int kBirthThreshold = 5;
constexpr unsigned kSevenByteShift = 56U;
constexpr int kPropagateSum = 9;
constexpr unsigned kByteMaskU = 255U;
constexpr int kByteHighBit = 7;
constexpr unsigned kHighBitShift = 7U;
constexpr int kResetBias = 127;
constexpr int kDecimalBase = 10;
constexpr unsigned kFourByteShift = 32U;
constexpr int kDecimalFourth = 10000;
constexpr U kLowerWordMask = 0xffffffffULL;
constexpr unsigned kTwoByteShift = 16U;
constexpr int kDecimalSquared = 100;
constexpr int kDecimalPeriod = 6;
constexpr int kByteMask = 255;
constexpr int kPropagateBias = 119;
constexpr int kGenerateBias = 118;

using Byte = std::uint8_t;
constexpr U mask(int lanes) {
    return bitplane_word::ones(static_cast<unsigned>(kByteWidth * lanes));
}
constexpr U lane_ones(int lanes) {
    return bitplane_word::byte_lane_ones(static_cast<unsigned>(lanes));
}
constexpr U reflect(U word, int lanes) {
    return bitplane_word::reflect_bytes({word, static_cast<unsigned>(lanes)});
}
struct Banks {
    U generate, q;
};
struct BanksInput {
    U pair_sum;
    int lanes;
};
inline Banks banks(BanksInput input) {
    const auto &[pair_sum, lanes] = input;
    U ones_mask = lane_ones(lanes);
    U hi = ones_mask << kHighBitShift;
    return {
        ((pair_sum + (kGenerateBias * ones_mask)) & hi) >> kHighBitShift,
        ((pair_sum + (kPropagateBias * ones_mask)) & hi) >> kHighBitShift,
    };
}
inline int carry_out(int pair_sum, int inlet) {
    return (pair_sum + inlet) / kDecimalBase;
}
inline int emit_digit(int pair_sum, int inlet) {
    return (pair_sum + inlet) % kDecimalBase;
}
struct Carry {
    U in, out;
    int exit;
};
struct SweepInput {
    Banks bank;
    int lanes;
    int inlet;
};
inline Carry sweep(SweepInput input) {
    const auto &[bank, lanes, inlet] = input;
    // EQ bytes propagate ff+0, GT generates ff+1. The ordinary integer
    // addition chain applies (I-E*S)^-1 in one packed operation.
    U propagating_bytes = bank.q * kByteMask;
    U accumulated = propagating_bytes + bank.generate + unsigned(inlet);
    U in = (accumulated ^ propagating_bytes ^ bank.generate) & lane_ones(lanes);
    int exit =
        lanes == kByteWidth
            ? static_cast<int>(accumulated < propagating_bytes)
            : int((accumulated >> static_cast<unsigned>(kByteWidth * lanes)) &
                  1U);
    return {
        in,
        (in >> kByteShift) |
            (U(exit) << static_cast<unsigned>(kByteWidth * (lanes - 1))),
        exit,
    };
}
inline Carry reverse_sweep(Banks bank, int lanes, int inlet) {
    auto reflected = sweep({
        {reflect(bank.generate, lanes), reflect(bank.q, lanes)},
        lanes,
        inlet,
    });
    U in = reflect(reflected.in, lanes);
    return {
        in,
        ((in << kByteShift) | unsigned(reflected.exit)) & mask(lanes),
        reflected.exit,
    };
}
inline U correction(Carry carry) {
    return carry.in - (kDecimalBase * carry.out);
}
// The existing Laurent consumer asks for mod lcm(7,198). Decimal powers
// repeat with period six after position zero; byte lanes evaluate by a
// three-level fixed radix reduction, not a digit-at-a-time loop.
constexpr std::uint64_t modulus = 1386;
inline U power10(std::size_t position) {
    constexpr U powers[] = {
        10, 100, 1000, 298, 208, 694,
    };
    return (position != 0U) ? powers[(position - 1) % kDecimalPeriod] : 1;
}
inline int mod(std::int64_t value) {
    constexpr auto ring = static_cast<std::int64_t>(modulus);
    return static_cast<int>(((value % ring) + ring) % ring);
}
inline U decimal(U word) {
    constexpr U m1 = 0x00ff00ff00ff00ffULL;
    constexpr U m2 = 0x0000ffff0000ffffULL;
    word = (word & m1) + (kDecimalBase * ((word >> kByteShift) & m1));
    word = (word & m2) + (kDecimalSquared * ((word >> kTwoByteShift) & m2));
    return (word & kLowerWordMask) +
           (kDecimalFourth * (word >> kFourByteShift));
}
// A weighted band accumulates the two exact signed-position readouts
// without reducing each tile. The admitted Laurent source extent is
// <= 20,000 digits after growth. Each tile contributes < 2*10^11,
// so even a maximal band sum fits in a signed 64-bit word. The birth and
// accumulator seams reduce at the band boundary.
inline U weighted_raw(U low, U high, int lanes, std::size_t start,
                      std::size_t width) {
    return (decimal(low) * power10(start)) +
           (decimal(reflect(high, lanes)) *
            power10(width - start - static_cast<std::size_t>(lanes)));
}
struct Residues {
    U forward = 0, reverse = 0;
};
inline void add_weight(Residues &residues, U lo, U hi, int lanes,
                       std::size_t position, std::size_t width) {
    const U low_weight = power10(position);
    const U high_weight =
        power10(width - position - static_cast<std::size_t>(lanes));
    residues.forward += (decimal(lo) * low_weight) +
                        (decimal(reflect(hi, lanes)) * high_weight);
    residues.reverse += (decimal(hi) * low_weight) +
                        (decimal(reflect(lo, lanes)) * high_weight);
}
inline void add_center(Residues &residues, int digit, std::size_t pos) {
    if (digit >= 0) {
        const U contribution = static_cast<U>(digit) * power10(pos);
        residues.forward += contribution;
        residues.reverse += contribution;
    }
}
struct BirthInput {
    Residues &residues;
    int birth;
    std::size_t width;
};
inline void add_birth(BirthInput input) {
    const auto &[residues, birth, width] = input;
    residues.forward %= modulus;
    residues.reverse %= modulus;
    if (birth != 0) {
        residues.forward = (residues.forward + power10(width)) % modulus;
        residues.reverse = ((kDecimalBase * residues.reverse) + 1) % modulus;
    }
}
// The source is still immutable throughout the join. One monotone cursor
// locates the first inward reset. A long EQ suffix is scanned once, never
// once per tile. For an even center the forward carry supplies the return
// when no inward reset exists. This guard is not part of the ActionID.
struct SourceInlet {
    const std::vector<U> &state;
    std::size_t count;
    int center;
    const std::vector<Byte> &tags;
    bool certified;
    std::size_t next = 0;
    int polarity = 0;
    struct Position {
        std::size_t block_index;
        int forward;
    };
    int after(Position input) {
        const auto &[block_index, forward] = input;
        const int center_fallback =
            center < 0 ? forward : static_cast<int>(center >= 5);
        if (certified) {
            int tag = tags[block_index];
            return tag < 2 ? tag : center_fallback;
        }
        if (next <= block_index) {
            next = block_index + 1;
            for (; next < state.size(); ++next) {
                int lanes = int(std::min<std::size_t>(
                    kByteWidth, count - (kByteWidth * next)));
                U word = state[next];
                U ones_mask = lane_ones(lanes);
                U reset = ((word ^ (kPropagateSum * ones_mask)) +
                           (kResetBias * ones_mask)) &
                          (ones_mask << kHighBitShift);
                if (reset != 0U) {
                    polarity = static_cast<int>(
                        ((word >> static_cast<unsigned>(
                                      std::countr_zero(reset) - kByteHighBit)) &
                         kByteMaskU) > kPropagateSum);
                    break;
                }
            }
        }
        return next < state.size() ? polarity : center_fallback;
    }
};
// Compile the exact physical first branch and the minimal weighted response
// to the second reverse inlet. The low word and zero-inlet high word are
// exact readout weights; the canonical ID is computed from reset support
// before evaluating either conditional second-tick endpoint.
struct JoinInput {
    U pair_word;
    int length;
    int born;
    int &first_inlet;
    int &forward_carry;
    int &shifted_high_digit;
    std::size_t block_index;
    SourceInlet &guard;
    U &low;
    U &high;
    U &middle;
    std::size_t width;
};
template <bool full> inline moore::ID join_guarded(JoinInput input) {
    const auto &[pair_word, length, born, first_inlet, forward_carry,
                 shifted_high_digit, block_index, guard, low, high, middle,
                 width] = input;
    int lanes = full ? kByteWidth : length;
    auto bank = banks({pair_word, lanes});
    auto first_forward = sweep({bank, lanes, first_inlet});
    first_inlet = first_forward.exit;
    int reverse_inlet = guard.after({block_index, first_inlet});
    auto first_reverse = reverse_sweep(bank, lanes, reverse_inlet);
    U lo = (pair_word + correction(first_forward)) & mask(lanes);
    U hi = (pair_word + correction(first_reverse)) & mask(lanes);
    U mid = (lo + (born ? ((hi << kByteShift) | unsigned(shifted_high_digit))
                        : hi)) &
            mask(lanes);
    shifted_high_digit =
        int(hi >> static_cast<unsigned>(kByteWidth * (lanes - 1)));
    middle += weighted_raw(hi, lo, lanes, kByteWidth * block_index, width);
    auto midpoint_bank = banks({mid, lanes});
    U reset = lane_ones(lanes) ^ (midpoint_bank.q ^ midpoint_bank.generate);
    moore::ID id = moore::from_banks({reset, midpoint_bank.generate}, lanes);
    auto fwd = sweep({midpoint_bank, lanes, forward_carry});
    forward_carry = fwd.exit;
    low = (mid + correction(fwd)) & mask(lanes);
    high = (mid + correction(reverse_sweep(midpoint_bank, lanes, 0))) &
           mask(lanes);
    return id;
}
struct PullInput {
    moore::ID id;
    int length;
    int &inlet;
    U &high;
};
template <bool full> inline void pull_guarded(PullInput input) {
    const auto &[id, length, inlet, high] = input;
    int lanes = full ? kByteWidth : length;
    high = (high + (moore::deltas[moore::offset(lanes) + (id / 2)] &
                    (U(0) - unsigned(inlet)))) &
           mask(lanes);
    inlet = moore::exit(lanes, id, inlet);
}
struct WidthInput {
    const std::vector<U> &state;
    std::size_t count;
    int center;
};
inline int width_birth(WidthInput input) {
    const auto &[state, count, center] = input;
    for (std::size_t block_index = 0; block_index < state.size();
         ++block_index) {
        int lanes = int(std::min<std::size_t>(
            kByteWidth, count - (kByteWidth * block_index)));
        auto bank = banks({state[block_index], lanes});
        U reset = lane_ones(lanes) ^ (bank.q ^ bank.generate);
        if (reset != 0U) {
            return static_cast<int>((bank.generate & (reset & (~reset + 1))) !=
                                    0);
        }
    }
    return static_cast<int>(center >= kBirthThreshold);
}
inline U load(const Byte *digits, int lanes) {
    U word = 0;
    for (int lane = 0; lane < lanes; ++lane) {
        word |= U(digits[lane]) << static_cast<unsigned>(kByteWidth * lane);
    }
    return word;
}
inline void append(std::vector<U> &state, std::size_t &count, int pair_sum) {
    if (count % kByteWidth == 0) {
        state.push_back(0);
    }
    state[count / kByteWidth] |=
        U(pair_sum) << static_cast<unsigned>(kByteWidth * (count % kByteWidth));
    ++count;
}
struct AdvanceInput {
    const std::vector<Byte> &source;
    int center;
    U steps;
    LaurentProjection &projection;
};
struct SquareStep {
    std::vector<U> &state;
    std::vector<U> &low;
    std::vector<U> &high;
    std::vector<moore::ID> &ids;
    std::vector<Byte> &tags;
    bool &tags_valid;
    int &outer_tag;
    std::size_t &count;
    int &center;
    LaurentProjection &projection;
    LaurentWork &work;
    U &done;
    const int birth;
    const std::size_t blocks;
    const std::size_t width;
    Residues &endpoint;
    int first_inlet = 0;
    int forward_carry = 0;
    int shifted_high_digit = 1;
    int second_birth = -1;
    U middle = 0;
    std::size_t whole = 0;
    int rem = 0;
    int midcenter = 0;
    bool extra = false;
    int seam = 0;
    int seam_forward_inlet = 0;
    int reverse_inlet = 0;
    int inner = 0;
    int seam_low_digit = 0;
    int seam_high_digit = 0;
    int last = 1;
    int added = -1;
    int nearest = 2;
    void join() {
        ids.resize(blocks);
        SourceInlet guard{state, count, center, tags, tags_valid};
        whole = count / kByteWidth;
        rem = static_cast<int>(count % kByteWidth);
        for (std::size_t block_index = 0; block_index < whole; ++block_index) {
            auto id = join_guarded<true>({
                state[block_index],
                kByteWidth,
                birth,
                first_inlet,
                forward_carry,
                shifted_high_digit,
                block_index,
                guard,
                low[block_index],
                high[block_index],
                middle,
                width,
            });
            ids[block_index] = id;
            if (second_birth < 0 && !moore::transmits(kByteWidth, id)) {
                second_birth = id % 2;
            }
        }
        if (rem != 0) {
            auto id = join_guarded<false>({
                state[whole],
                rem,
                birth,
                first_inlet,
                forward_carry,
                shifted_high_digit,
                whole,
                guard,
                low[whole],
                high[whole],
                middle,
                width,
            });
            ids[whole] = id;
            if (second_birth < 0 && !moore::transmits(rem, id)) {
                second_birth = id % 2;
            }
        }
    }
    void midpoint() {
        midcenter = center < 0 ? -1 : emit_digit(2 * center, first_inlet);
        if (midcenter >= 0) {
            middle += static_cast<U>(midcenter) * power10(count);
        }
        middle %= modulus;
        if (birth != 0) {
            middle = ((kDecimalBase * middle) + 1) % modulus;
        }
        projection.second =
            mod(projection.second + int(middle) - projection.forward);
        projection.reverse = static_cast<int>(middle);
    }
    void seam_state() {
        extra = (birth != 0) && center >= 0;
        seam = extra ? midcenter + shifted_high_digit : 0;
        if (birth != 0) {
            midcenter = center < 0 ? shifted_high_digit : -1;
        }
        if (second_birth < 0 && extra && seam != kPropagateSum) {
            second_birth = static_cast<int>(seam > kPropagateSum);
        }
        if (second_birth < 0) {
            second_birth = static_cast<int>(midcenter >= kBirthThreshold);
        }
        seam_forward_inlet = forward_carry;
        if (extra) {
            forward_carry = carry_out(seam, forward_carry);
        }
        reverse_inlet = midcenter < 0
                            ? forward_carry
                            : static_cast<int>(midcenter >= kBirthThreshold);
        inner = midcenter < 0 ? -1 : emit_digit(2 * midcenter, forward_carry);
        seam_low_digit = 0;
        seam_high_digit = 0;
        if (extra) {
            seam_low_digit = emit_digit(seam, seam_forward_inlet);
            seam_high_digit = emit_digit(seam, reverse_inlet);
            reverse_inlet = carry_out(seam, reverse_inlet);
        }
        if (extra) {
            add_weight(endpoint, static_cast<U>(seam_low_digit),
                       static_cast<U>(seam_high_digit), 1, count,
                       width + static_cast<std::size_t>(birth));
        }
        add_center(endpoint, inner, count + static_cast<std::size_t>(extra));
        // The second birth is decided by the midpoint's first reset
        // (or its center), before the reverse readout. Fold while
        // pulling back; a shifted high lane patches the already
        // completed next word. No separate spatial folding traversal.
    }
    void prepare_fold() {
        last = 1;
        if (blocks != 0U) {
            int lanes = (rem != 0) ? rem : kByteWidth;
            last = int(high.back() >>
                       static_cast<unsigned>(kByteWidth * (lanes - 1))) +
                   reverse_inlet;
            if (last == kDecimalBase) {
                last = 0;
            }
        }
        // Carry guards for the next band are composed while finalizing
        // this band, in reverse spatial order. No separate guard scan.
        // The possible added pair is known from the center and the
        // high lane at the old last column, before any word is folded.
        added = -1;
        if (extra) {
            added =
                seam_low_digit + ((second_birth != 0) ? last : seam_high_digit);
        } else if ((second_birth != 0) && inner >= 0) {
            added = inner + last;
        }
        tags.resize(
            (count + static_cast<std::size_t>(added >= 0) + kByteHighBit) /
            kByteWidth);
        nearest = 2;
        if (added >= 0 && (rem == 0)) {
            tags[blocks] = 2;
            if (added != kPropagateSum) {
                nearest = static_cast<int>(added > kPropagateSum);
            }
        }
    }
    struct Tile {
        std::size_t block_index;
        int lanes;
    };
    void certify(Tile tile) {
        auto [block_index, lanes] = tile;
        U pair_word = state[block_index];
        if (added >= 0 && rem != 0 && block_index == whole) {
            pair_word |= U(added) << static_cast<unsigned>(kByteWidth * rem);
            ++lanes;
        }
        tags[block_index] = Byte(nearest);
        U ones_mask = lane_ones(lanes);
        U reset = ((pair_word ^ (kPropagateSum * ones_mask)) +
                   (kResetBias * ones_mask)) &
                  (ones_mask << kHighBitShift);
        if (reset != 0U) {
            nearest = static_cast<int>(
                ((pair_word >> static_cast<unsigned>(std::countr_zero(reset) -
                                                     kByteHighBit)) &
                 kByteMaskU) > kPropagateSum);
        }
    }
    template <bool born, bool full>
    void finish(std::size_t block_index, int lanes) {
        lanes = full ? kByteWidth : lanes;
        U high_word = high[block_index];
        pull_guarded<full>({ids[block_index], lanes, reverse_inlet, high_word});
        add_weight(endpoint, low[block_index], high_word, lanes,
                   kByteWidth * block_index,
                   width + static_cast<std::size_t>(birth));
        if constexpr (born) {
            state[block_index] =
                (low[block_index] + (high_word << kByteShift)) & mask(lanes);
            if (block_index + 1 < blocks) {
                state[block_index + 1] += high_word >> kSevenByteShift;
                certify({
                    block_index + 1,
                    block_index + 1 == whole && rem != 0 ? rem : kByteWidth,
                });
            }
            if (!block_index) {
                state[block_index] += 1;
                certify({block_index, lanes});
            }
        } else {
            state[block_index] = low[block_index] + high_word;
            certify({block_index, lanes});
        }
    }
    void fold() {
        if (second_birth != 0) {
            if (rem != 0) {
                finish<true, false>(whole, rem);
            }
            for (std::size_t block_index = whole; block_index-- > 0;) {
                finish<true, true>(block_index, kByteWidth);
            }
        } else {
            if (rem != 0) {
                finish<false, false>(whole, rem);
            }
            for (std::size_t block_index = whole; block_index-- > 0;) {
                finish<false, true>(block_index, kByteWidth);
            }
        }
    }
    void complete() {
        tags_valid = true;
        outer_tag = nearest;
        if (reverse_inlet != second_birth) {
            throw std::logic_error("wide second birth guard mismatch");
        }
        add_birth({
            endpoint,
            reverse_inlet,
            width + static_cast<std::size_t>(birth),
        });
        projection.first =
            mod(projection.first + int(endpoint.forward) - projection.reverse);
        projection.forward = static_cast<int>(endpoint.forward);
        projection.reverse = static_cast<int>(endpoint.reverse);
        if (extra) {
            append(state, count,
                   seam_low_digit +
                       ((reverse_inlet != 0) ? last : seam_high_digit));
            last = seam_high_digit;
        }
        if ((reverse_inlet != 0) && inner >= 0) {
            append(state, count, inner + last);
            center = -1;
        } else {
            {
                center = (reverse_inlet != 0) ? last : inner;
            }
        }
        work.births += static_cast<U>(birth + reverse_inlet);
        ++work.bands;
        done += 2;
    }
};
struct SingleStep {
    std::vector<U> &state;
    std::vector<U> &low;
    std::vector<U> &high;
    std::size_t &count;
    int &center;
    LaurentProjection &projection;
    LaurentWork &work;
    U &done;
    const int birth;
    const std::size_t blocks;
    const std::size_t width;
    Residues &endpoint;
    void execute() {
        int forward_inlet = 0;
        for (std::size_t block_index = 0; block_index < blocks; ++block_index) {
            int lanes = int(std::min<std::size_t>(
                kByteWidth, count - (block_index * kByteWidth)));
            U pair_word = state[block_index];
            auto carry =
                sweep({banks({pair_word, lanes}), lanes, forward_inlet});
            low[block_index] = (pair_word + correction(carry)) & mask(lanes);
            forward_inlet = carry.exit;
        }
        int reverse_inlet = center < 0
                                ? forward_inlet
                                : static_cast<int>(center >= kBirthThreshold);
        int inner = center < 0 ? -1 : emit_digit(2 * center, forward_inlet);
        for (std::size_t block_index = blocks; block_index-- > 0;) {
            int lanes = int(std::min<std::size_t>(
                kByteWidth, count - (block_index * kByteWidth)));
            U pair_word = state[block_index];
            auto carry =
                reverse_sweep(banks({pair_word, lanes}), lanes, reverse_inlet);
            high[block_index] = (pair_word + correction(carry)) & mask(lanes);
            reverse_inlet = carry.exit;
        }
        if (reverse_inlet != birth) {
            throw std::logic_error("wide last birth mismatch");
        }
        for (std::size_t block_index = 0; block_index < blocks; ++block_index) {
            add_weight(endpoint, low[block_index], high[block_index],
                       int(std::min<std::size_t>(
                           kByteWidth, count - (block_index * kByteWidth))),
                       kByteWidth * block_index, width);
        }
        add_center(endpoint, inner, count);
        add_birth({endpoint, birth, width});
        projection.second =
            mod(projection.second + int(endpoint.reverse) - projection.forward);
        projection.forward = static_cast<int>(endpoint.forward);
        projection.reverse = static_cast<int>(endpoint.reverse);
        int last = 1;
        for (std::size_t block_index = 0; block_index < blocks; ++block_index) {
            int lanes = int(std::min<std::size_t>(
                kByteWidth, count - (block_index * kByteWidth)));
            U high_word = high[block_index];
            state[block_index] =
                (low[block_index] +
                 ((birth != 0) ? ((high_word << kByteShift) | unsigned(last))
                               : high_word)) &
                mask(lanes);
            last = int(high_word >>
                       static_cast<unsigned>(kByteWidth * (lanes - 1)));
        }
        if ((birth != 0) && inner >= 0) {
            append(state, count, inner + last);
            center = -1;
        } else {
            {
                center = (birth != 0) ? last : inner;
            }
        }
        work.births += static_cast<U>(birth);
        ++work.bands;
        ++done;
    }
};
inline void advance_weighted(AdvanceInput input) {
    const auto &[source, original_input_center, steps, projection] = input;
    int center = original_input_center;
    LaurentWork &work = projection.work;
    const int original_center = center;
    std::size_t count = source.size();
    std::vector<U> state;
    std::vector<U> low;
    std::vector<U> high;
    std::vector<moore::ID> ids;
    std::vector<Byte> tags;
    bool tags_valid = false;
    int outer_tag = 2;
    state.reserve((count + (steps / 2) + kByteWidth) / kByteWidth);
    for (std::size_t position = 0; position < count; position += kByteWidth) {
        state.push_back(
            load(source.data() + position,
                 int(std::min<std::size_t>(kByteWidth, count - position))));
    }
    for (U done = 0; done < steps;) {
        bool square = steps - done >= 2;
        const int tagged_birth =
            outer_tag < 2 ? outer_tag : static_cast<int>(center >= 5);
        const int birth =
            tags_valid ? tagged_birth : width_birth({state, count, center});
        const std::size_t blocks = state.size();
        const std::size_t width =
            (2 * count) + static_cast<std::size_t>(center >= 0);
        low.resize(blocks);
        high.resize(blocks);
        Residues endpoint;
        if (square) {
            SquareStep step{
                state,     low,    high,   ids,        tags, tags_valid,
                outer_tag, count,  center, projection, work, done,
                birth,     blocks, width,  endpoint,
            };
            step.join();
            step.midpoint();
            step.seam_state();
            step.prepare_fold();
            step.fold();
            step.complete();
        } else {
            SingleStep step{
                state, low,  high,  count,  center, projection,
                work,  done, birth, blocks, width,  endpoint,
            };
            step.execute();
        }
        work.weighted_tiles += (square ? 2 : 1) * blocks;
        if ((2 * count) + static_cast<std::size_t>(center >= 0) !=
            (2 * source.size()) +
                static_cast<std::size_t>(original_center >= 0) + work.births) {
            throw std::logic_error("wide moving center mismatch");
        }
    }
}
} // namespace causal_add::wide

#endif // NUMBER_COMPILER_NATIVE_WIDE_LAURENT_HPP
