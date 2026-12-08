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
using Byte = std::uint8_t;
constexpr U mask(int lanes) {
    return bitplane_word::ones(static_cast<unsigned>(8 * lanes));
}
constexpr U lane_ones(int lanes) {
    return bitplane_word::byte_lane_ones(static_cast<unsigned>(lanes));
}
constexpr U reflect(U word, int lanes) {
    return bitplane_word::reflect_bytes(word, static_cast<unsigned>(lanes));
}
struct Banks {
    U generate, q;
};
inline Banks banks(U pair_sum, int lanes) {
    U ones_mask = lane_ones(lanes), hi = ones_mask << 7U;
    return {
        ((pair_sum + (118 * ones_mask)) & hi) >> 7U,
        ((pair_sum + (119 * ones_mask)) & hi) >> 7U,
    };
}
inline int carry_out(int pair_sum, int inlet) {
    return (pair_sum + inlet) / 10;
}
inline int emit_digit(int pair_sum, int inlet) {
    return (pair_sum + inlet) % 10;
}
struct Carry {
    U in, out;
    int exit;
};
inline Carry sweep(Banks bank, int lanes, int inlet) {
    // EQ bytes propagate ff+0, GT generates ff+1. The ordinary integer
    // addition chain applies (I-E*S)^-1 in one packed operation.
    U propagating_bytes = bank.q * 255,
      accumulated = propagating_bytes + bank.generate + unsigned(inlet);
    U in = (accumulated ^ propagating_bytes ^ bank.generate) & lane_ones(lanes);
    int exit =
        lanes == 8
            ? static_cast<int>(accumulated < propagating_bytes)
            : int((accumulated >> static_cast<unsigned>(8 * lanes)) & 1U);
    return {
        in,
        (in >> 8U) | (U(exit) << static_cast<unsigned>(8 * (lanes - 1))),
        exit,
    };
}
inline Carry reverse_sweep(Banks bank, int lanes, int inlet) {
    auto reflected = sweep(
        {reflect(bank.generate, lanes), reflect(bank.q, lanes)}, lanes, inlet);
    U in = reflect(reflected.in, lanes);
    return {
        in,
        ((in << 8U) | unsigned(reflected.exit)) & mask(lanes),
        reflected.exit,
    };
}
inline U correction(Carry carry) { return carry.in - (10 * carry.out); }
// The existing Laurent consumer asks for mod lcm(7,198). Decimal powers
// repeat with period six after position zero; byte lanes evaluate by a
// three-level fixed radix reduction, not a digit-at-a-time loop.
constexpr std::uint64_t modulus = 1386;
inline U power10(std::size_t position) {
    constexpr U powers[] = {
        10, 100, 1000, 298, 208, 694,
    };
    return (position != 0U) ? powers[(position - 1) % 6] : 1;
}
inline int mod(std::int64_t value) {
    constexpr auto ring = static_cast<std::int64_t>(modulus);
    return static_cast<int>(((value % ring) + ring) % ring);
}
inline U decimal(U word) {
    constexpr U m1 = 0x00ff00ff00ff00ffULL, m2 = 0x0000ffff0000ffffULL;
    word = (word & m1) + (10 * ((word >> 8U) & m1));
    word = (word & m2) + (100 * ((word >> 16U) & m2));
    return (word & 0xffffffffULL) + (10000 * (word >> 32U));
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
inline void add_birth(Residues &residues, int birth, std::size_t width) {
    residues.forward %= modulus;
    residues.reverse %= modulus;
    if (birth != 0) {
        residues.forward = (residues.forward + power10(width)) % modulus;
        residues.reverse = ((10 * residues.reverse) + 1) % modulus;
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
    int after(std::size_t block_index, int forward) {
        const int center_fallback =
            center < 0 ? forward : static_cast<int>(center >= 5);
        if (certified) {
            int tag = tags[block_index];
            return tag < 2 ? tag : center_fallback;
        }
        if (next <= block_index) {
            next = block_index + 1;
            for (; next < state.size(); ++next) {
                int lanes = int(std::min<std::size_t>(8, count - (8 * next)));
                U word = state[next], ones_mask = lane_ones(lanes);
                U reset = ((word ^ (9 * ones_mask)) + (127 * ones_mask)) &
                          (ones_mask << 7U);
                if (reset != 0U) {
                    polarity = static_cast<int>(
                        ((word >>
                          static_cast<unsigned>(std::countr_zero(reset) - 7)) &
                         255U) > 9);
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
template <bool full>
inline moore::ID join_guarded(U pair_word, int length, int born,
                              int &first_inlet, int &forward_carry,
                              int &shifted_high_digit, std::size_t block_index,
                              SourceInlet &guard, U &low, U &high, U &middle,
                              std::size_t width) {
    int lanes = full ? 8 : length;
    auto bank = banks(pair_word, lanes);
    auto first_forward = sweep(bank, lanes, first_inlet);
    first_inlet = first_forward.exit;
    int reverse_inlet = guard.after(block_index, first_inlet);
    auto first_reverse = reverse_sweep(bank, lanes, reverse_inlet);
    U lo = (pair_word + correction(first_forward)) & mask(lanes),
      hi = (pair_word + correction(first_reverse)) & mask(lanes);
    U mid = (lo + (born ? ((hi << 8U) | unsigned(shifted_high_digit)) : hi)) &
            mask(lanes);
    shifted_high_digit = int(hi >> static_cast<unsigned>(8 * (lanes - 1)));
    middle += weighted_raw(hi, lo, lanes, 8 * block_index, width);
    auto midpoint_bank = banks(mid, lanes);
    U reset = lane_ones(lanes) ^ (midpoint_bank.q ^ midpoint_bank.generate);
    moore::ID id = moore::from_banks(reset, midpoint_bank.generate, lanes);
    auto fwd = sweep(midpoint_bank, lanes, forward_carry);
    forward_carry = fwd.exit;
    low = (mid + correction(fwd)) & mask(lanes);
    high = (mid + correction(reverse_sweep(midpoint_bank, lanes, 0))) &
           mask(lanes);
    return id;
}
template <bool full>
inline void pull_guarded(moore::ID id, int length, int &inlet, U &high) {
    int lanes = full ? 8 : length;
    high = (high + (moore::deltas[moore::offset(lanes) + (id / 2)] &
                    (U(0) - unsigned(inlet)))) &
           mask(lanes);
    inlet = moore::exit(lanes, id, inlet);
}
inline int width_birth(const std::vector<U> &state, std::size_t count,
                       int center) {
    for (std::size_t block_index = 0; block_index < state.size();
         ++block_index) {
        int lanes = int(std::min<std::size_t>(8, count - (8 * block_index)));
        auto bank = banks(state[block_index], lanes);
        U reset = lane_ones(lanes) ^ (bank.q ^ bank.generate);
        if (reset != 0U) {
            return static_cast<int>((bank.generate & (reset & (~reset + 1))) !=
                                    0);
        }
    }
    return static_cast<int>(center >= 5);
}
inline U load(const Byte *digits, int lanes) {
    U word = 0;
    for (int lane = 0; lane < lanes; ++lane) {
        word |= U(digits[lane]) << static_cast<unsigned>(8 * lane);
    }
    return word;
}
inline void append(std::vector<U> &state, std::size_t &count, int pair_sum) {
    if (count % 8 == 0) {
        state.push_back(0);
    }
    state[count / 8] |= U(pair_sum) << static_cast<unsigned>(8 * (count % 8));
    ++count;
}
inline void advance_weighted(const std::vector<Byte> &source, int center,
                             U steps, LaurentProjection &projection) {
    LaurentWork &work = projection.work;
    const int original_center = center;
    std::size_t count = source.size();
    std::vector<U> state, low, high;
    std::vector<moore::ID> ids;
    std::vector<Byte> tags;
    bool tags_valid = false;
    int outer_tag = 2;
    state.reserve((count + (steps / 2) + 8) / 8);
    for (std::size_t position = 0; position < count; position += 8) {
        state.push_back(load(source.data() + position,
                             int(std::min<std::size_t>(8, count - position))));
    }
    for (U done = 0; done < steps;) {
        bool square = steps - done >= 2;
        const int tagged_birth =
            outer_tag < 2 ? outer_tag : static_cast<int>(center >= 5);
        const int birth =
            tags_valid ? tagged_birth : width_birth(state, count, center);
        const std::size_t blocks = state.size();
        const std::size_t width =
            (2 * count) + static_cast<std::size_t>(center >= 0);
        low.resize(blocks);
        high.resize(blocks);
        Residues endpoint;
        if (square) {
            ids.resize(blocks);
            SourceInlet guard{state, count, center, tags, tags_valid};
            int first_inlet = 0, forward_carry = 0, shifted_high_digit = 1,
                second_birth = -1;
            U middle = 0;
            std::size_t whole = count / 8;
            int rem = static_cast<int>(count % 8);
            for (std::size_t block_index = 0; block_index < whole;
                 ++block_index) {
                auto id = join_guarded<true>(
                    state[block_index], 8, birth, first_inlet, forward_carry,
                    shifted_high_digit, block_index, guard, low[block_index],
                    high[block_index], middle, width);
                ids[block_index] = id;
                if (second_birth < 0 && !moore::transmits(8, id)) {
                    second_birth = id % 2;
                }
            }
            if (rem != 0) {
                auto id = join_guarded<false>(
                    state[whole], rem, birth, first_inlet, forward_carry,
                    shifted_high_digit, whole, guard, low[whole], high[whole],
                    middle, width);
                ids[whole] = id;
                if (second_birth < 0 && !moore::transmits(rem, id)) {
                    second_birth = id % 2;
                }
            }
            int midcenter =
                center < 0 ? -1 : emit_digit(2 * center, first_inlet);
            if (midcenter >= 0) {
                middle += static_cast<U>(midcenter) * power10(count);
            }
            middle %= modulus;
            if (birth != 0) {
                middle = ((10 * middle) + 1) % modulus;
            }
            projection.second =
                mod(projection.second + int(middle) - projection.forward);
            projection.reverse = static_cast<int>(middle);
            bool extra = (birth != 0) && center >= 0;
            int seam = extra ? midcenter + shifted_high_digit : 0;
            if (birth != 0) {
                midcenter = center < 0 ? shifted_high_digit : -1;
            }
            if (second_birth < 0 && extra && seam != 9) {
                second_birth = static_cast<int>(seam > 9);
            }
            if (second_birth < 0) {
                second_birth = static_cast<int>(midcenter >= 5);
            }
            int seam_forward_inlet = forward_carry;
            if (extra) {
                forward_carry = carry_out(seam, forward_carry);
            }
            int reverse_inlet = midcenter < 0
                                    ? forward_carry
                                    : static_cast<int>(midcenter >= 5);
            int inner = midcenter < 0
                            ? -1
                            : emit_digit(2 * midcenter, forward_carry),
                seam_low_digit = 0, seam_high_digit = 0;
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
            add_center(endpoint, inner,
                       count + static_cast<std::size_t>(extra));
            // The second birth is decided by the midpoint's first reset
            // (or its center), before the reverse readout. Fold while
            // pulling back; a shifted high lane patches the already
            // completed next word. No separate spatial folding traversal.
            int last = 1;
            if (blocks != 0U) {
                int lanes = (rem != 0) ? rem : 8;
                last =
                    int(high.back() >> static_cast<unsigned>(8 * (lanes - 1))) +
                    reverse_inlet;
                if (last == 10) {
                    last = 0;
                }
            }
            // Carry guards for the next band are composed while finalizing
            // this band, in reverse spatial order. No separate guard scan.
            // The possible added pair is known from the center and the
            // high lane at the old last column, before any word is folded.
            int added = -1;
            if (extra) {
                added = seam_low_digit +
                        ((second_birth != 0) ? last : seam_high_digit);
            } else if ((second_birth != 0) && inner >= 0) {
                added = inner + last;
            }
            tags.resize((count + static_cast<std::size_t>(added >= 0) + 7) / 8);
            int nearest = 2;
            if (added >= 0 && (rem == 0)) {
                tags[blocks] = 2;
                if (added != 9) {
                    nearest = static_cast<int>(added > 9);
                }
            }
            auto certify = [&](std::size_t block_index, int lanes) {
                U pair_word = state[block_index];
                if (added >= 0 && rem && block_index == whole) {
                    pair_word |= U(added) << static_cast<unsigned>(8 * rem);
                    ++lanes;
                }
                tags[block_index] = Byte(nearest);
                U ones_mask = lane_ones(lanes),
                  reset = ((pair_word ^ (9 * ones_mask)) + (127 * ones_mask)) &
                          (ones_mask << 7U);
                if (reset) {
                    nearest = ((pair_word >> static_cast<unsigned>(
                                                 std::countr_zero(reset) - 7)) &
                               255U) > 9;
                }
            };
            auto finish = [&]<bool born, bool full>(std::size_t block_index,
                                                    int lanes) {
                lanes = full ? 8 : lanes;
                U high_word = high[block_index];
                pull_guarded<full>(ids[block_index], lanes, reverse_inlet,
                                   high_word);
                add_weight(endpoint, low[block_index], high_word, lanes,
                           8 * block_index,
                           width + static_cast<std::size_t>(birth));
                if constexpr (born) {
                    state[block_index] =
                        (low[block_index] + (high_word << 8U)) & mask(lanes);
                    if (block_index + 1 < blocks) {
                        state[block_index + 1] += high_word >> 56U;
                        certify(block_index + 1,
                                block_index + 1 == whole && rem ? rem : 8);
                    }
                    if (!block_index) {
                        state[block_index] += 1;
                        certify(block_index, lanes);
                    }
                } else {
                    state[block_index] = low[block_index] + high_word;
                    certify(block_index, lanes);
                }
            };
            if (second_birth != 0) {
                if (rem != 0) {
                    finish.template operator()<true, false>(whole, rem);
                }
                for (std::size_t block_index = whole; block_index-- > 0;) {
                    finish.template operator()<true, true>(block_index, 8);
                }
            } else {
                if (rem != 0) {
                    finish.template operator()<false, false>(whole, rem);
                }
                for (std::size_t block_index = whole; block_index-- > 0;) {
                    finish.template operator()<false, true>(block_index, 8);
                }
            }
            tags_valid = true;
            outer_tag = nearest;
            if (reverse_inlet != second_birth) {
                throw std::logic_error("wide second birth guard mismatch");
            }
            add_birth(endpoint, reverse_inlet,
                      width + static_cast<std::size_t>(birth));
            projection.first = mod(projection.first + int(endpoint.forward) -
                                   projection.reverse);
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
        } else {
            int forward_inlet = 0;
            for (std::size_t block_index = 0; block_index < blocks;
                 ++block_index) {
                int lanes =
                    int(std::min<std::size_t>(8, count - (block_index * 8)));
                U pair_word = state[block_index];
                auto carry =
                    sweep(banks(pair_word, lanes), lanes, forward_inlet);
                low[block_index] =
                    (pair_word + correction(carry)) & mask(lanes);
                forward_inlet = carry.exit;
            }
            int reverse_inlet =
                    center < 0 ? forward_inlet : static_cast<int>(center >= 5),
                inner = center < 0 ? -1 : emit_digit(2 * center, forward_inlet);
            for (std::size_t block_index = blocks; block_index-- > 0;) {
                int lanes =
                    int(std::min<std::size_t>(8, count - (block_index * 8)));
                U pair_word = state[block_index];
                auto carry = reverse_sweep(banks(pair_word, lanes), lanes,
                                           reverse_inlet);
                high[block_index] =
                    (pair_word + correction(carry)) & mask(lanes);
                reverse_inlet = carry.exit;
            }
            if (reverse_inlet != birth) {
                throw std::logic_error("wide last birth mismatch");
            }
            for (std::size_t block_index = 0; block_index < blocks;
                 ++block_index) {
                add_weight(
                    endpoint, low[block_index], high[block_index],
                    int(std::min<std::size_t>(8, count - (block_index * 8))),
                    8 * block_index, width);
            }
            add_center(endpoint, inner, count);
            add_birth(endpoint, birth, width);
            projection.second = mod(projection.second + int(endpoint.reverse) -
                                    projection.forward);
            projection.forward = static_cast<int>(endpoint.forward);
            projection.reverse = static_cast<int>(endpoint.reverse);
            int last = 1;
            for (std::size_t block_index = 0; block_index < blocks;
                 ++block_index) {
                int lanes =
                    int(std::min<std::size_t>(8, count - (block_index * 8)));
                U high_word = high[block_index];
                state[block_index] =
                    (low[block_index] +
                     ((birth != 0) ? ((high_word << 8U) | unsigned(last))
                                   : high_word)) &
                    mask(lanes);
                last = int(high_word >> static_cast<unsigned>(8 * (lanes - 1)));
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
