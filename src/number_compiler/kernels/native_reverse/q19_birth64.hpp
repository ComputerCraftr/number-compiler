#ifndef NUMBER_COMPILER_Q19_BIRTH64_HPP
#define NUMBER_COMPILER_Q19_BIRTH64_HPP

#include "../native_common/bitplane_word.hpp"
#include <array>
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <string_view>
#include <utility>

namespace q19_birth64 {
inline constexpr int bank_fixed_bytes = 1024;
inline constexpr int carry_state_count = 20;
inline constexpr int decimal_radix = 10;
inline constexpr int max_digit = 9;
inline constexpr int max_pair_sum = 18;
inline constexpr unsigned summary_bits = 8U;
inline constexpr int table_response_slots = 40;
inline constexpr int word_bits = 64;
inline constexpr unsigned word_bits_u = 64U;
using Word = std::uint64_t;
using Planes = std::array<Word, 4>;
using Action = std::array<std::uint8_t, table_response_slots>;

inline Word rev(Word value, unsigned count) {
    return count == word_bits
               ? bitplane_word::reverse_bits(value)
               : bitplane_word::reverse_bits(value) >> (word_bits_u - count);
}
inline Word inlet(Word greater, Word equal, unsigned carry, Word mask) {
    return (((greater | equal) + greater + Word(carry)) ^ equal) & mask;
}
struct InletMask {
    Word incoming;
    Word mask;
};
inline Planes increment(Planes digits, InletMask values) {
    const auto [incoming, mask] = values;
    Word carry = incoming;
    for (auto &bit : digits) {
        Word next = bit & carry;
        bit ^= carry;
        carry = next;
    }
    Word ten = digits[3] & digits[1];
    digits[3] ^= ten;
    digits[1] ^= ten;
    for (auto &bit : digits) {
        bit &= mask;
    }
    return digits;
}
inline std::pair<Word, Word> compare_sum(const Planes &left,
                                         const Planes &right, Word mask) {
    Planes sum{};
    Word carry = 0;
    for (unsigned idx = 0; idx < 4; ++idx) {
        sum[idx] = left[idx] ^ right[idx] ^ carry;
        carry = (left[idx] & right[idx]) | (carry & (left[idx] ^ right[idx]));
    }
    Word greater = carry | (sum[3] & (sum[2] | sum[1]));
    Word equal = sum[3] & ~sum[2] & ~sum[1] & sum[0] & ~carry;
    return {greater & mask, equal & mask};
}
struct Block {
    Planes base{};
    Word greater = 0, equal = 0;
    unsigned size;
    explicit Block(std::string_view pairs) : size(unsigned(pairs.size())) {
        if (size == 0 || size > word_bits) {
            throw std::invalid_argument("invalid Q19 birth block width");
        }
        for (unsigned idx = 0; idx < size; ++idx) {
            unsigned digit = static_cast<unsigned char>(pairs[idx]);
            if (digit > max_pair_sum) {
                throw std::invalid_argument("invalid Q19 pair sum");
            }
            Word bit = Word(1) << idx;
            greater |= (digit > max_digit ? bit : 0);
            equal |= (digit == max_digit ? bit : 0);
            digit %= decimal_radix;
            for (unsigned lane = 0; lane < 4; ++lane) {
                if (((digit >> lane) & 1U) != 0U) {
                    base[lane] |= bit;
                }
            }
        }
    }
};
inline Action issue_prefix(const Block &block, unsigned count) {
    if ((count == 0U) || count > block.size) {
        throw std::invalid_argument("invalid Q19 prefix");
    }
    const Word mask = count == 64 ? ~Word(0) : (Word(1) << count) - 1;
    const auto &base = block.base;
    const Word greater = block.greater & mask;
    const Word equal = block.equal & mask;
    Action out{};
    for (unsigned forward = 0; forward < 2; ++forward) {
        Word cin = inlet(greater, equal, forward, mask);
        Word next = greater | (equal & cin);
        Planes low = increment(base, {cin, mask});
        for (unsigned prior = 0; prior < decimal_radix; ++prior) {
            Planes previous{};
            for (unsigned lane = 0; lane < 4; ++lane) {
                previous[lane] =
                    ((base[lane] << 1U) | Word((prior >> lane) & 1U)) & mask;
            }
            unsigned mapping = 0;
            for (unsigned right = 0; right < 4; ++right) {
                Word ug = rev(greater, count);
                Word ue = rev(equal, count);
                Word uc = inlet(ug, ue, right & 1U, mask);
                Word outer = rev(ug | (ue & uc), count);
                Planes high = increment(previous, {outer, mask});
                const auto [vg, ve] = compare_sum(low, high, mask);
                Word vrg = rev(vg, count);
                Word vre = rev(ve, count);
                Word vc = inlet(vrg, vre, right >> 1U, mask);
                Word inner = vrg | (vre & vc);
                unsigned sheet =
                    unsigned((rev(outer, count) >> (count - 1)) & 1U) +
                    (2U * unsigned((inner >> (count - 1)) & 1U));
                mapping |= sheet << (2U * right);
            }
            std::size_t state = (std::size_t(decimal_radix) * forward) + prior;
            out[2 * state] = std::uint8_t(
                (decimal_radix * ((next >> (count - 1)) & 1U)) +
                (((base[0] >> (count - 1)) & 1U) +
                 (2U * ((base[1] >> (count - 1)) & 1U)) +
                 (4U * ((base[2] >> (count - 1)) & 1U)) +
                 (summary_bits * ((base[3] >> (count - 1)) & 1U))));
            out[(2 * state) + 1] = std::uint8_t(mapping);
        }
    }
    return out;
}
inline Action issue(std::string_view pairs) {
    Block block(pairs);
    return issue_prefix(block, block.size);
}
struct OrderedActions {
    const Action &left;
    const Action &right;
};
inline Action compose(OrderedActions values) {
    const auto &[left, right] = values;
    Action out{};
    for (std::size_t state = 0; state < carry_state_count; ++state) {
        std::size_t middle = left[2 * state];
        unsigned leftmap = left[(2 * state) + 1];
        if (middle >= carry_state_count) {
            throw std::invalid_argument("invalid Q19 action state");
        }
        unsigned rightmap = right[(2 * middle) + 1];
        unsigned result = 0;
        if (right[2 * middle] >= carry_state_count) {
            throw std::invalid_argument("invalid Q19 action state");
        }
        for (unsigned sheet = 0; sheet < 4; ++sheet) {
            result |= ((leftmap >> (2 * ((rightmap >> (2 * sheet)) & 3U))) & 3U)
                      << (2 * sheet);
        }
        out[2 * state] = right[2 * middle];
        out[(2 * state) + 1] = std::uint8_t(result);
    }
    return out;
}
inline bool singleton(const Action &action, unsigned state) {
    unsigned row = action[(2 * state) + 1];
    unsigned bits = 0;
    for (unsigned sheet = 0; sheet < 4; ++sheet) {
        bits |= 1U << ((row >> ((2 * sheet) + 1)) & 1U);
    }
    return bits == 1 || bits == 2;
}
struct Search {
    Action action;
    unsigned inspected = 0, blocks = 0, compositions = 0, evaluations = 0;
    bool found = false;
};
inline Search search(std::string_view pairs, Action initial, unsigned state) {
    if (pairs.empty() || pairs.size() > bank_fixed_bytes ||
        state >= carry_state_count) {
        throw std::invalid_argument("invalid Q19 search geometry");
    }
    Search out;
    out.action = initial;
    for (std::size_t start = 0; start < pairs.size(); start += word_bits) {
        Block block(pairs.substr(start, word_bits));
        ++out.blocks;
        Action whole = compose({out.action, issue_prefix(block, block.size)});
        ++out.evaluations;
        ++out.compositions;
        if (singleton(whole, state)) {
            unsigned low = 1;
            unsigned high = block.size;
            while (low < high) {
                unsigned mid = low + ((high - low) / 2);
                Action probe = compose({out.action, issue_prefix(block, mid)});
                ++out.evaluations;
                ++out.compositions;
                if (singleton(probe, state)) {
                    high = mid;
                } else {
                    low = mid + 1;
                }
            }
            out.action = compose({out.action, issue_prefix(block, low)});
            ++out.evaluations;
            ++out.compositions;
            out.inspected = unsigned(start) + low;
            out.found = true;
            return out;
        }
        out.action = whole;
    }
    out.inspected = unsigned(pairs.size());
    return out;
}
} // namespace q19_birth64
#endif
