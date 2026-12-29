#ifndef NUMBER_COMPILER_SMALL_RADIX_HPP
#define NUMBER_COMPILER_SMALL_RADIX_HPP
#include "../native_common/bitplane_word.hpp"
#include <cstddef>
// Dense Q3/Q5 Boolean planes; one native carry inverse per 64 columns.
#include <cstdint>
#include <stdexcept>
#include <vector>
namespace small_radix {
inline constexpr int max_steps = 1000000;
inline constexpr int max_width = 4000000;
inline constexpr unsigned long long max_work = 200000000ULL;
inline constexpr int word_bits = 64;
inline constexpr int word_mask = 63;
using U = std::uint64_t;
struct Result {
    std::vector<std::uint8_t> digits;
    U rows = 0, words = 0, full_words = 0, births = 0;
};
struct Carry {
    U in;
    bool out;
};
inline Carry invert(U generate, U propagate, bool inlet, unsigned count) {
    U low = generate | propagate;
    U partial = low + generate;
    U sum = partial + U(inlet);
    return {
        (sum ^ low ^ generate) & bitplane_word::ones(count),
        count >= word_bits ? (partial < low || sum < partial)
                           : ((sum >> count) & 1U) != 0U,
    };
}
inline U opposite(const std::vector<U> &plane, std::size_t count,
                  std::size_t word, unsigned pad) {
    U low = bitplane_word::reverse_bits(plane[count - 1 - word]);
    if (pad == 0U) {
        return low;
    }
    return (low >> pad) |
           (word + 1 < count
                ? bitplane_word::reverse_bits(plane[count - 2 - word])
                      << (word_bits - pad)
                : 0);
}
struct PlaneWords {
    const std::vector<U> &lo;
    const std::vector<U> &hi;
    std::vector<U> &nl;
    std::vector<U> &nh;
    std::size_t count;
    std::size_t word;
    unsigned pad;
    bool carry;
};
template <int Radix> bool advance_word(PlaneWords state) {
    auto &[lo, hi, nl, nh, count, word, pad, carry] = state;
    const unsigned bits = word + 1 == count ? 64 - pad : 64;
    const U mask = bitplane_word::ones(bits);
    const U low = lo[word];
    const U reflected = opposite(lo, count, word, pad) & mask;
    if constexpr (Radix == 2) {
        U eq = low ^ reflected;
        U gt = low & reflected;
        auto carries = invert(gt, eq, carry, bits);
        nl[word] = eq ^ carries.in;
        carry = carries.out;
    } else {
        U a2 = hi[word];
        U b2 = opposite(hi, count, word, pad) & mask;
        U a0 = mask & ~(low | a2);
        U b0 = mask & ~(reflected | b2);
        U eq = (a2 & b0) | (a0 & b2) | (low & reflected);
        U gt = (a2 & reflected) | (low & b2) | (a2 & b2);
        U r1 = (low & b0) | (a0 & reflected) | (a2 & b2);
        U r0 = mask & ~(r1 | eq);
        auto carries = invert(gt, eq, carry, bits);
        nl[word] = (r1 & ~carries.in) | (r0 & carries.in);
        nh[word] = (eq & ~carries.in) | (r1 & carries.in);
        carry = carries.out;
    }
    return carry;
}
struct OutputPlanes {
    const std::vector<U> &lo;
    const std::vector<U> &hi;
    std::size_t width;
};
template <int Radix> void unpack_digits(Result &result, OutputPlanes planes) {
    const auto &[lo, hi, width] = planes;
    result.digits.resize(width);
    for (std::size_t index = 0; index < width; ++index) {
        result.digits[index] =
            std::uint8_t((lo[index / word_bits] >> (index % word_bits)) & 1U);
        if constexpr (Radix == 3) {
            result.digits[index] |= std::uint8_t(
                ((hi[index / word_bits] >> (index % word_bits)) & 1U) << 1U);
        }
    }
}
struct InputPlanes {
    std::vector<U> &lo;
    std::vector<U> &hi;
    std::size_t width;
};
template <int Radix>
void pack_digits(const std::vector<std::uint8_t> &source, InputPlanes planes) {
    auto &[lo, hi, width] = planes;
    for (std::size_t index = 0; index < width; ++index) {
        if (source[index] >= Radix) {
            throw std::invalid_argument("invalid digit");
        }
        lo[index / word_bits] |= U(source[index] & 1U) << (index % word_bits);
        if constexpr (Radix == 3) {
            hi[index / word_bits] |= U(source[index] >> 1U)
                                     << (index % word_bits);
        }
    }
}
template <int Radix>
Result advance(const std::vector<std::uint8_t> &source, U steps) {
    if (source.empty() || (source.size() > 1 && source.back() == 0)) {
        throw std::invalid_argument("noncanonical source");
    }
    if (steps > max_steps || source.size() + steps > max_width ||
        steps * ((source.size() + steps + word_mask) / word_bits) > max_work) {
        throw std::invalid_argument("small radix word-work budget exceeded");
    }
    std::size_t width = source.size();
    std::size_t cap = (width + steps + word_mask) / word_bits;
    std::vector<U> lo(cap);
    std::vector<U> hi(Radix == 3 ? cap : 0);
    std::vector<U> nl(cap);
    std::vector<U> nh(Radix == 3 ? cap : 0);
    pack_digits<Radix>(source, {lo, hi, width});
    Result result;
    for (U tick = 0; tick < steps; ++tick) {
        const std::size_t count = (width + 63) / 64;
        const unsigned pad = unsigned((count * 64) - width);
        bool carry = false;
        for (std::size_t word = 0; word < count; ++word) {
            carry =
                advance_word<Radix>({lo, hi, nl, nh, count, word, pad, carry});
        }
        result.words += count;
        result.full_words += width / word_bits;
        ++result.rows;
        if (carry) {
            if (width % word_bits == 0) {
                nl[count] = 1;
                if constexpr (Radix == 3) {
                    nh[count] = 0;
                }
            } else {
                nl[count - 1] |= U{1} << (width % word_bits);
            }
            ++width;
            ++result.births;
        }
        lo.swap(nl);
        if constexpr (Radix == 3) {
            hi.swap(nh);
        }
    }
    unpack_digits<Radix>(result, {lo, hi, width});
    return result;
}
} // namespace small_radix
#endif
