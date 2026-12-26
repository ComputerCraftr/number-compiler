#ifndef NUMBER_COMPILER_NATIVE_REVERSE_XOR_RATIONAL_QUERY_HPP
#define NUMBER_COMPILER_NATIVE_REVERSE_XOR_RATIONAL_QUERY_HPP

#include "octal_word_action.hpp"

#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>

// Bounded native proposals only. The Python source owner must independently
// check every returned witness, replay its original charge, and publish none
// until the corresponding check succeeds.
namespace xor_rational_query {
constexpr unsigned max_digits = 32;
constexpr unsigned max_band = 24;
constexpr unsigned max_lower = 8;

struct Band {
    std::array<std::uint8_t, max_digits> fraction{};
    std::array<std::uint8_t, max_digits> product{};
    std::array<std::uint8_t, max_lower> lower{};
    std::array<std::uint8_t, max_band> left{};
    std::array<std::uint8_t, max_band> right{};
    std::array<std::uint8_t, max_band> output{};
    unsigned fraction_size{};
    unsigned product_size{};
    unsigned lower_size{};
    unsigned count{};
    unsigned incoming{};
    unsigned issuer_work{};
    unsigned selected_actions{};
};

struct Proposal {
    std::array<Band, 3> bands{};
    unsigned synchronized{};
    unsigned source_digits{};
    unsigned selected_actions{};
};

class Source {
  public:
    Source(unsigned numerator, unsigned denominator, unsigned multiplier)
        : denominator_(denominator), remainder_(numerator),
          multiplier_(multiplier),
          digit_cost_(static_cast<unsigned>(std::bit_width(denominator)) + 8U) {
    }

    bool band(int start, unsigned count, unsigned max_tail, Band &out) {
        out.count = count;
        if (multiplier_ == 3U) {
            const auto bits =
                static_cast<unsigned>(std::bit_width(denominator_));
            out.issuer_work += bits * bits;
        }
        unsigned carry = 0;
        const auto fraction_digit = [&](unsigned pos, unsigned &digit) {
            if (pos >= max_digits) {
                return false;
            }
            if (pos >= out.fraction_size) {
                out.issuer_work += (pos + 1U - out.fraction_size) * digit_cost_;
                while (global_size_ <= pos) {
                    const auto scaled = 8U * remainder_;
                    digits_[global_size_++] =
                        static_cast<std::uint8_t>(scaled / denominator_);
                    remainder_ = scaled % denominator_;
                }
                while (out.fraction_size <= pos) {
                    out.fraction[out.fraction_size] =
                        digits_[out.fraction_size];
                    ++out.fraction_size;
                }
            }
            digit = out.fraction[pos];
            return true;
        };
        const auto product_digit = [&](unsigned pos, unsigned &digit) {
            if (pos >= max_digits) {
                return false;
            }
            while (out.product_size <= pos) {
                unsigned input = 0;
                if (!fraction_digit(out.product_size, input)) {
                    return false;
                }
                ++out.issuer_work;
                const auto value = (multiplier_ * input) + carry;
                carry = value / 8U;
                out.product[out.product_size++] =
                    static_cast<std::uint8_t>(value % 8U);
            }
            digit = out.product[pos];
            return true;
        };
        const auto first_digit = [&](int position, unsigned &digit) {
            return position < 0
                       ? fraction_digit(static_cast<unsigned>(-position - 1),
                                        digit)
                       : product_digit(static_cast<unsigned>(position), digit);
        };
        unsigned prefix = 0, denominator = 1;
        bool resolved = false;
        for (unsigned used = 1; used <= max_tail && used <= max_lower; ++used) {
            out.issuer_work +=
                static_cast<unsigned>(std::bit_width(denominator)) + 1U;
            denominator *= 8U;
            unsigned digit = 0;
            if (!first_digit(-start + static_cast<int>(used) - 1, digit)) {
                return false;
            }
            out.lower[out.lower_size++] = static_cast<std::uint8_t>(digit);
            prefix = (8U * prefix) + digit;
            const auto low = multiplier_ * prefix / denominator;
            const auto high = multiplier_ * (prefix + 1U) / denominator;
            if (low == high) {
                out.incoming = low;
                resolved = true;
                break;
            }
        }
        if (!resolved) {
            return false;
        }
        for (unsigned index = 0; index < count; ++index) {
            ++out.issuer_work;
            const auto position = start + static_cast<int>(index);
            unsigned left_digit = 0, right_digit = 0;
            if (!first_digit(position, left_digit) ||
                !first_digit(-1 - position, right_digit)) {
                return false;
            }
            out.left[index] = static_cast<std::uint8_t>(left_digit);
            out.right[index] = static_cast<std::uint8_t>(right_digit);
        }
        unsigned inlet = out.incoming;
        for (unsigned base = 0; base < count; base += 20U) {
            const unsigned length = (count - base < 20U) ? count - base : 20U;
            std::uint64_t left = 0, right = 0;
            for (unsigned offset = 0; offset < length; ++offset) {
                left |= static_cast<std::uint64_t>(out.left[base + offset])
                        << (3U * offset);
                right |= static_cast<std::uint64_t>(out.right[base + offset])
                         << (3U * offset);
            }
            const auto row =
                octal_word::selected(left, right, length, multiplier_, inlet);
            inlet = row.outlet;
            ++out.selected_actions;
            for (unsigned offset = 0; offset < length; ++offset) {
                out.output[base + offset] = static_cast<std::uint8_t>(
                    (row.digits >> (3U * offset)) & 7U);
            }
        }
        out.issuer_work += out.fraction_size + out.product_size +
                           out.lower_size + (2U * count);
        return true;
    }

    unsigned source_digits() const { return global_size_; }

  private:
    unsigned denominator_;
    unsigned remainder_;
    unsigned multiplier_;
    unsigned digit_cost_;
    unsigned global_size_{};
    std::array<std::uint8_t, max_digits> digits_{};
};

inline bool issue(unsigned numerator, unsigned denominator, unsigned high,
                  unsigned fractional, unsigned max_tail, unsigned multiplier,
                  Proposal &out) {
    if (numerator == 0 || numerator >= denominator || denominator > 255 ||
        high == 0 || high > max_band || fractional == 0 ||
        fractional > max_band || max_tail == 0 ||
        (multiplier != 2U && multiplier != 3U) ||
        (multiplier == 3U && denominator % 3U == 0U)) {
        return false;
    }
    Source source(numerator, denominator, multiplier);
    if (!source.band(0, 1, max_tail, out.bands[0])) {
        return false;
    }
    out.selected_actions += out.bands[0].selected_actions;
    if (!source.band(0, high, max_tail, out.bands[1])) {
        return false;
    }
    out.selected_actions += out.bands[1].selected_actions;
    const auto &hi = out.bands[1];
    bool found = false;
    for (unsigned index = 0; index < high; ++index) {
        if (hi.output[index] == 0) {
            out.synchronized = index;
            found = true;
            break;
        }
    }
    if (!found) {
        const auto index = high - 1U;
        const auto digit = hi.right[index];
        const auto left = hi.left[index];
        const auto other = static_cast<unsigned>(left ^ hi.output[index]);
        const auto scaled = multiplier * digit;
        const auto first = (scaled + ((left + 8U - (scaled % 8U)) % 8U)) / 8U;
        const auto second = (scaled + ((other + 8U - (scaled % 8U)) % 8U)) / 8U;
        if (first != second) {
            return false;
        }
        out.synchronized = high;
    }
    // Longer integer-band proposals are not issued by this bounded owner.
    if (out.synchronized > 1) {
        return false;
    }
    if (!source.band(-static_cast<int>(fractional), fractional, max_tail,
                     out.bands[2])) {
        return false;
    }
    out.selected_actions += out.bands[2].selected_actions;
    out.source_digits = source.source_digits();
    return true;
}
} // namespace xor_rational_query
#endif
