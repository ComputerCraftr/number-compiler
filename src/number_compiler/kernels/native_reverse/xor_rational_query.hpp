#ifndef NUMBER_COMPILER_NATIVE_REVERSE_XOR_RATIONAL_QUERY_HPP
#define NUMBER_COMPILER_NATIVE_REVERSE_XOR_RATIONAL_QUERY_HPP

#include "octal_word_action.hpp"

#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>

// Bounded native proposals only. The Python source owner must independently
// check every returned witness, replay its original charge, and publish none
// until the corresponding check succeeds.
namespace xor_rational_query {
constexpr unsigned max_digits = 32;
constexpr unsigned max_whole = 5;
constexpr unsigned max_product = max_digits + max_whole;
constexpr unsigned max_band = 24;
constexpr unsigned max_lower = 8;
constexpr unsigned octal_radix = 8U;
constexpr unsigned minimum_precision = 8U;
constexpr unsigned selected_word_digits = 20U;
constexpr unsigned digit_mask = 7U;
constexpr unsigned max_projection_digits = 10U;
constexpr unsigned max_rational_numerator = 65535U;
constexpr unsigned max_small_radicand = 255U;
constexpr unsigned max_root_whole = 15U;

struct Band {
    std::array<std::uint8_t, max_digits> fraction{};
    std::array<std::uint8_t, max_whole> whole{};
    std::array<std::uint8_t, max_product> product{};
    std::array<std::uint8_t, max_lower> lower{};
    std::array<std::uint8_t, max_band> left{};
    std::array<std::uint8_t, max_band> right{};
    std::array<std::uint8_t, max_band> output{};
    unsigned whole_size{};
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
    unsigned source_digit_divmods{};
    unsigned selected_actions{};
    unsigned integer_digits{};
};

using RootRefine = bool (*)(void *, unsigned,
                            std::array<std::uint8_t, max_digits> &);
using PrecisionCost = unsigned (*)(void *);

struct RationalInput {
    unsigned numerator;
    unsigned denominator;
    unsigned multiplier;
};
struct RootInput {
    unsigned numerator;
    unsigned denominator;
    unsigned multiplier;
    unsigned whole;
    RootRefine refine;
    void *context;
};
struct ExternalInput {
    unsigned multiplier;
    unsigned whole;
    RootRefine refine;
    void *context;
    unsigned initial_cost;
    PrecisionCost precision_cost;
};
struct BandRequest {
    int start;
    unsigned count;
    unsigned max_tail;
};
struct SourceQuery {
    unsigned high;
    unsigned fractional;
    unsigned max_tail;
    unsigned multiplier;
};
class Source {
  public:
    explicit Source(RationalInput input)
        : denominator_(input.denominator),
          remainder_(input.numerator % input.denominator),
          multiplier_(input.multiplier),
          whole_value_(input.numerator / input.denominator),
          digit_cost_(static_cast<unsigned>(std::bit_width(input.denominator)) +
                      octal_radix) {
        set_whole();
    }
    explicit Source(RootInput input)
        : denominator_(input.denominator), remainder_(0U),
          multiplier_(input.multiplier), whole_value_(input.whole),
          digit_cost_(static_cast<unsigned>(std::bit_width(input.denominator)) +
                      octal_radix),
          root_numerator_(input.numerator), root_refine_(input.refine),
          root_context_(input.context) {
        set_whole();
    }
    explicit Source(ExternalInput input)
        : denominator_(1U), remainder_(0U), multiplier_(input.multiplier),
          whole_value_(input.whole), digit_cost_(0U),
          root_refine_(input.refine), root_context_(input.context),
          initial_cost_(input.initial_cost),
          precision_cost_(input.precision_cost) {
        set_whole();
    }

  private:
    struct ReadState {
        Band &out;
        unsigned carry = 0;
    };
    bool refine_fraction(ReadState &state, unsigned pos) {
        auto &out = state.out;
        const auto next = pos + 1U > 2U * out.fraction_size
                              ? pos + 1U
                              : 2U * out.fraction_size;
        const auto target = next < minimum_precision ? minimum_precision : next;
        if (target > max_digits) {
            return false;
        }
        if (precision_cost_ == nullptr) {
            out.issuer_work += root_precision_work(target);
        }
        if (!root_refine_(root_context_, target, digits_)) {
            return false;
        }
        if (precision_cost_ != nullptr) {
            out.issuer_work += precision_cost_(root_context_);
        }
        global_size_ = std::max(global_size_, target);
        while (out.fraction_size < target) {
            out.fraction[out.fraction_size] = digits_[out.fraction_size];
            ++out.fraction_size;
        }
        return true;
    }
    void extend_rational(ReadState &state, unsigned pos) {
        auto &out = state.out;
        out.issuer_work += (pos + 1U - out.fraction_size) * digit_cost_;
        while (global_size_ <= pos && remainder_ != 0U) {
            const auto scaled = octal_radix * remainder_;
            digits_[global_size_++] =
                static_cast<std::uint8_t>(scaled / denominator_);
            remainder_ = scaled % denominator_;
            ++source_digit_divmods_;
        }
        if (global_size_ <= pos) {
            // Unissued digit slots are zero-initialized. A zero
            // remainder certifies the entire remaining suffix.
            global_size_ = pos + 1U;
        }
        while (out.fraction_size <= pos) {
            out.fraction[out.fraction_size] = digits_[out.fraction_size];
            ++out.fraction_size;
        }
    }
    bool fraction_digit(ReadState &state, unsigned pos, unsigned &digit) {
        auto &out = state.out;
        if (pos >= max_digits) {
            return false;
        }
        if (pos >= out.fraction_size) {
            if (root_refine_ != nullptr) {
                if (!refine_fraction(state, pos)) {
                    return false;
                }
            } else {
                extend_rational(state, pos);
            }
        }
        digit = out.fraction[pos];
        return true;
    }
    bool product_digit(ReadState &state, unsigned pos, unsigned &digit) {
        auto &out = state.out;
        auto &carry = state.carry;
        if (pos >= max_product) {
            return false;
        }
        while (out.product_size <= pos) {
            unsigned input = 0;
            if (out.product_size < width_) {
                input = whole_[width_ - 1U - out.product_size];
            } else if (!fraction_digit(state, out.product_size - width_,
                                       input)) {
                return false;
            }
            ++out.issuer_work;
            const auto value = (multiplier_ * input) + carry;
            carry = value / octal_radix;
            out.product[out.product_size++] =
                static_cast<std::uint8_t>(value % octal_radix);
        }
        digit = out.product[pos];
        return true;
    }
    bool first_digit(ReadState &state, int position, unsigned &digit) {
        if (position < 0) {
            return fraction_digit(state, static_cast<unsigned>(-position - 1),
                                  digit);
        }
        const auto pos = static_cast<unsigned>(position);
        if (!product_digit(state, pos, digit)) {
            return false;
        }
        if (pos < width_) {
            digit ^= whole_[pos];
        }
        return true;
    }
    bool resolve_inlet(ReadState &state, BandRequest request) {
        auto &out = state.out;
        const auto [start, count, max_tail] = request;
        (void)count;
        unsigned prefix = 0;
        unsigned denominator = 1;
        bool resolved = false;
        for (unsigned used = 1; used <= max_tail && used <= max_lower; ++used) {
            out.issuer_work +=
                static_cast<unsigned>(std::bit_width(denominator)) + 1U;
            denominator *= octal_radix;
            unsigned digit = 0;
            if (!first_digit(state,
                             static_cast<int>(width_) - start +
                                 static_cast<int>(used) - 1,
                             digit)) {
                return false;
            }
            out.lower[out.lower_size++] = static_cast<std::uint8_t>(digit);
            prefix = (octal_radix * prefix) + digit;
            const auto low = multiplier_ * prefix / denominator;
            const auto high = multiplier_ * (prefix + 1U) / denominator;
            if (low == high) {
                out.incoming = low;
                resolved = true;
                break;
            }
        }
        return resolved;
    }
    bool populate_faces(ReadState &state, BandRequest request) {
        auto &out = state.out;
        const auto [start, count, max_tail] = request;
        (void)max_tail;
        for (unsigned index = 0; index < count; ++index) {
            ++out.issuer_work;
            const auto position = start + static_cast<int>(index);
            unsigned left_digit = 0;
            unsigned right_digit = 0;
            if (!first_digit(state, position, left_digit) ||
                !first_digit(state, static_cast<int>(width_) - 1 - position,
                             right_digit)) {
                return false;
            }
            out.left[index] = static_cast<std::uint8_t>(left_digit);
            out.right[index] = static_cast<std::uint8_t>(right_digit);
        }
        return true;
    }
    void select_output(Band &out, unsigned count) const {
        unsigned inlet = out.incoming;
        for (unsigned base = 0; base < count; base += selected_word_digits) {
            const unsigned length = (count - base < selected_word_digits)
                                        ? count - base
                                        : selected_word_digits;
            std::uint64_t left = 0;
            std::uint64_t right = 0;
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
                    (row.digits >> (3U * offset)) & digit_mask);
            }
        }
    }

  public:
    bool band(BandRequest request, Band &out) {
        const auto [start, count, max_tail] = request;
        (void)start;
        (void)max_tail;
        out.count = count;
        out.whole_size = width_;
        out.whole = whole_;
        out.issuer_work +=
            width_ * (static_cast<unsigned>(std::bit_width(whole_value_)) + 1U);
        if (precision_cost_ != nullptr) {
            out.issuer_work += initial_cost_;
        } else if (root_refine_ != nullptr) {
            out.issuer_work +=
                (2U * root_work(static_cast<unsigned>(
                          std::bit_width(root_numerator_)))) +
                root_work(static_cast<unsigned>(std::bit_width(denominator_)));
        } else if (multiplier_ == 3U) {
            const auto bits =
                static_cast<unsigned>(std::bit_width(denominator_));
            out.issuer_work += bits * bits;
        }
        ReadState state{out, 0};
        if (!resolve_inlet(state, request) || !populate_faces(state, request)) {
            return false;
        }
        select_output(out, count);
        out.issuer_work += out.whole_size + out.fraction_size +
                           out.product_size + out.lower_size + (2U * count);
        return true;
    }

    unsigned source_digits() const { return global_size_; }
    unsigned source_digit_divmods() const { return source_digit_divmods_; }
    unsigned width() const { return width_; }

  private:
    void set_whole() {
        auto whole = whole_value_;
        while (whole != 0U) {
            whole_[width_++] = static_cast<std::uint8_t>(whole % octal_radix);
            whole /= octal_radix;
        }
    }
    static unsigned root_work(unsigned bits) {
        return bits <= 1U ? 0U : ((bits + 1U) / 2U) * 2U;
    }
    unsigned root_precision_work(unsigned digits) const {
        const auto scale_bits = octal_radix * digits;
        const auto numerator_bits =
            static_cast<unsigned>(std::bit_width(root_numerator_));
        const auto denominator_bits =
            static_cast<unsigned>(std::bit_width(denominator_));
        const auto quotient_bits =
            numerator_bits + scale_bits >= denominator_bits
                ? numerator_bits + scale_bits - denominator_bits + 1U
                : 0U;
        const auto scale_work =
            scale_bits * static_cast<unsigned>(std::bit_width(2U * digits));
        return (3U * (scale_work + root_work(quotient_bits))) +
               (octal_radix * digits);
    }
    unsigned denominator_;
    unsigned remainder_;
    unsigned multiplier_;
    unsigned whole_value_;
    unsigned width_{};
    std::array<std::uint8_t, max_whole> whole_{};
    unsigned digit_cost_;
    unsigned global_size_{};
    unsigned source_digit_divmods_{};
    std::array<std::uint8_t, max_digits> digits_{};
    unsigned root_numerator_{};
    RootRefine root_refine_{};
    void *root_context_{};
    unsigned initial_cost_{};
    PrecisionCost precision_cost_{};
};

inline bool issue_source(Source &source, SourceQuery query, Proposal &out) {
    const auto [high, fractional, max_tail, multiplier] = query;
    if (!source.band({0, 1, max_tail}, out.bands[0])) {
        return false;
    }
    out.selected_actions += out.bands[0].selected_actions;
    if (!source.band({static_cast<int>(source.width()), high, max_tail},
                     out.bands[1])) {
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
        const auto first =
            (scaled +
             ((left + octal_radix - (scaled % octal_radix)) % octal_radix)) /
            octal_radix;
        const auto second =
            (scaled +
             ((other + octal_radix - (scaled % octal_radix)) % octal_radix)) /
            octal_radix;
        if (first != second) {
            return false;
        }
        out.synchronized = high;
    }
    out.synchronized += source.width();
    // The projection fits ten octal digits in the unsigned return field.
    // Join the low row to the already issued high row at the physical marker.
    const auto width = source.width();
    if (out.synchronized > max_projection_digits ||
        (width == 0U && out.synchronized > 1U)) {
        return false;
    }
    const auto &first_band = out.bands[0];
    if (width == 0U) {
        if (out.synchronized != 0U) {
            out.integer_digits = first_band.output[0];
        }
    } else {
        if (width > first_band.product_size ||
            out.synchronized - width > first_band.fraction_size) {
            return false;
        }
        std::uint64_t left = 0;
        std::uint64_t right = 0;
        for (unsigned index = 0; index < width; ++index) {
            const auto digit = static_cast<std::uint64_t>(
                first_band.product[index] ^ first_band.whole[index]);
            left |= digit << (3U * index);
            right |= digit << (3U * (width - 1U - index));
        }
        const auto row = octal_word::selected(left, right, width, multiplier,
                                              first_band.incoming);
        if (row.outlet != hi.incoming) {
            return false;
        }
        out.integer_digits = static_cast<unsigned>(row.digits);
        ++out.selected_actions;
        for (unsigned index = width; index < out.synchronized; ++index) {
            out.integer_digits |=
                static_cast<unsigned>(hi.output[index - width]) << (3U * index);
        }
    }
    if (!source.band({-static_cast<int>(fractional), fractional, max_tail},
                     out.bands[2])) {
        return false;
    }
    out.selected_actions += out.bands[2].selected_actions;
    out.source_digits = source.source_digits();
    out.source_digit_divmods = source.source_digit_divmods();
    return true;
}
inline bool issue(unsigned numerator, unsigned denominator, unsigned high,
                  unsigned fractional, unsigned max_tail, unsigned multiplier,
                  Proposal &out) {
    if (numerator == 0 || numerator > max_rational_numerator ||
        denominator <= 1U || denominator > max_small_radicand ||
        numerator % denominator == 0U || high == 0 || high > max_band ||
        fractional == 0 || fractional > max_band || max_tail == 0 ||
        (multiplier != 2U && multiplier != 3U) ||
        (multiplier == 3U && denominator % 3U == 0U)) {
        return false;
    }
    Source source(RationalInput{numerator, denominator, multiplier});
    return issue_source(source, {high, fractional, max_tail, multiplier}, out);
}

inline bool issue_root(unsigned numerator, unsigned denominator, unsigned whole,
                       unsigned high, unsigned fractional, unsigned max_tail,
                       unsigned multiplier, RootRefine refine, void *context,
                       Proposal &out) {
    if (numerator == 0 || numerator > max_small_radicand || denominator == 0 ||
        denominator > max_small_radicand || whole > max_root_whole ||
        high == 0 || high > selected_word_digits || fractional == 0 ||
        fractional > max_band || max_tail == 0 ||
        (multiplier != 2U && multiplier != 3U) || refine == nullptr) {
        return false;
    }
    Source source(
        RootInput{numerator, denominator, multiplier, whole, refine, context});
    return issue_source(source, {high, fractional, max_tail, multiplier}, out);
}
} // namespace xor_rational_query
#endif
