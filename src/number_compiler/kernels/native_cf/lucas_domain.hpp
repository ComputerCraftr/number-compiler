#ifndef NUMBER_COMPILER_CF_LUCAS_DOMAIN_HPP
#define NUMBER_COMPILER_CF_LUCAS_DOMAIN_HPP

#include "../native_common/hash_mix.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <limits>
#include <stdexcept>
#include <unordered_map>

#ifdef __SIZEOF_INT128__
namespace number_compiler::cf_lucas {
// Port of the Pow5 donor's live arithmetic carry key and six-port
// point-pair coefficient contraction. No phase paths are retained.
using U = std::uint64_t;
using Wide = __uint128_t;
using Key = std::array<Wide, 2>;
constexpr unsigned digit_alphabet_size = 5U;
constexpr unsigned decimal_radix = 10U;
constexpr unsigned port_count = 6U;
constexpr unsigned mask_count = 1U << port_count;
constexpr unsigned word_bits = std::numeric_limits<U>::digits;
constexpr unsigned permutation_slots = port_count * port_count * port_count;
using Value = std::array<U, port_count>;

struct KeyHash {
    std::size_t operator()(const Key &key) const noexcept {
        U hash_value = 0;
        for (Wide element : key) {
            hash_value = native::mix64(hash_value ^ U(element));
            hash_value = native::mix64(hash_value ^ U(element >> word_bits));
        }
        return hash_value;
    }
};
using Table = std::unordered_map<Key, Value, KeyHash>;

constexpr unsigned point(unsigned digit, unsigned port) {
    constexpr std::array<unsigned, digit_alphabet_size> inverse{0, 1, 3, 2, 4};
    if (port == digit_alphabet_size) {
        return (digit + 1) % digit_alphabet_size;
    }
    return port == 0 ? digit_alphabet_size
                     : (digit + 1 + inverse[port]) % digit_alphabet_size;
}
struct Digits {
    std::array<std::array<unsigned, port_count>, digit_alphabet_size> ports{};
    std::array<std::array<U, mask_count>, digit_alphabet_size> columns{};
    constexpr Digits() {
        for (unsigned digit = 0; digit < digit_alphabet_size; ++digit) {
            for (unsigned index = 0; index < port_count; ++index) {
                ports[digit][index] = point(digit, index);
            }
            for (unsigned mask = 0; mask < mask_count; ++mask) {
                for (unsigned index = 0; index < port_count; ++index) {
                    columns[digit][mask] |= U((mask >> index) & 1U)
                                            << ports[digit][index];
                }
            }
        }
    }
};
inline constexpr Digits digits{};
inline U move(U value, unsigned left_digit, unsigned right_digit) {
    U out = 0;
    for (unsigned index = 0; index < port_count; ++index) {
        out |= digits.columns[right_digit][(value >> (port_count * index)) &
                                           (mask_count - 1U)]
               << (port_count * digits.ports[left_digit][index]);
    }
    return out;
}
inline unsigned bits(Wide value) {
    U hi = U(value >> word_bits);
    U lo = U(value);
    return (hi != 0U) ? word_bits + unsigned(std::bit_width(hi))
                      : unsigned(std::bit_width(lo));
}
struct Budget : std::exception {
}; // no partial coefficient is returned on refusal
struct Work {
    U limit, cap, used = 0, peak = 0, stages = 0, separator_joins = 0;
    void charge(U cost) {
        if (cost > limit - used) {
            throw Budget{};
        }
        used += cost;
    }
};

// The same cut law drives parity, exact integer counts and joint support.
struct EmittedDigits {
    unsigned &left;
    unsigned &right;
};
struct Cut {
    unsigned remaining, chains, divisor, limbs = 0;
    bool close, shared;
    Key next{}, shifts{}, moduli{};
    Cut(unsigned remaining_bits, unsigned columns, bool joint,
        const Key &powers, const Key &multipliers)
        : remaining(remaining_bits), chains(joint ? 1 : 2),
          divisor(remaining_bits <= columns ? decimal_radix : 2),
          close(remaining_bits <= columns), shared(joint) {
        for (unsigned slot = 0; slot < chains; ++slot) {
            next[slot] =
                close ? powers[slot] / digit_alphabet_size : powers[slot];
            shifts[slot] = powers[slot] *
                           (multipliers[slot] & ((Wide(1) << remaining) - 1));
            moduli[slot] = next[slot] << (remaining - 1);
            limbs +=
                (std::max(bits(powers[slot]) + remaining, bits(shifts[slot])) +
                 (word_bits - 1U)) /
                word_bits;
        }
    }
    Key step(const Key &key, unsigned input_bit, EmittedDigits emitted) const {
        Key child{};
        Key quotient{};
        std::array<unsigned, 2> residue{};
        for (unsigned slot = 0; slot < chains; ++slot) {
            Wide shifted = key[slot] + ((input_bit != 0U) ? shifts[slot] : 0);
            quotient[slot] = shifted / divisor;
            residue[slot] = unsigned(shifted % divisor);
            if (remaining > 1) {
                child[slot] = quotient[slot] % moduli[slot];
            }
        }
        if (close) {
            emitted.left = shared ? unsigned(quotient[0] % digit_alphabet_size)
                                  : residue[0] / 2;
            emitted.right = shared ? residue[0] / 2 : residue[1] / 2;
        }
        return child;
    }
};
// A projective permutation is uniquely determined by the images of 0,1,2.
// Close the finite projective action generated by the digit letters, then
// precompute its relative transport a E b^-1. No physical phase is a key.
using Perm = std::array<unsigned, port_count>;
constexpr unsigned perm_key(const Perm &permutation) {
    return (port_count * port_count * permutation[0]) +
           (port_count * permutation[1]) + permutation[2];
}
constexpr Perm identity_perm{0, 1, 2, 3, 4, 5};
constexpr unsigned identity_key = perm_key(identity_perm);
struct Relative {
    std::array<Perm, permutation_slots> perms{};
    std::array<bool, permutation_slots> seen{};
    std::array<std::array<std::array<unsigned, permutation_slots>,
                          digit_alphabet_size>,
               digit_alphabet_size>
        image{};
    constexpr Relative() {
        std::array<unsigned, permutation_slots> queue{};
        unsigned size = 1;
        queue[0] = identity_key;
        perms[identity_key] = identity_perm;
        seen[identity_key] = true;
        for (unsigned index = 0; index < size; ++index) {
            for (unsigned left_digit = 0; left_digit < digit_alphabet_size;
                 ++left_digit) {
                Perm permutation{};
                for (unsigned slot = 0; slot < port_count; ++slot) {
                    permutation[slot] =
                        digits.ports[left_digit][perms[queue[index]][slot]];
                }
                unsigned code = perm_key(permutation);
                if (!seen[code]) {
                    seen[code] = true;
                    perms[code] = permutation;
                    queue[size++] = code;
                }
            }
        }
        for (unsigned left_digit = 0; left_digit < digit_alphabet_size;
             ++left_digit) {
            for (unsigned right_digit = 0; right_digit < digit_alphabet_size;
                 ++right_digit) {
                Perm inv{};
                for (unsigned slot = 0; slot < port_count; ++slot) {
                    inv[digits.ports[right_digit][slot]] = slot;
                }
                for (unsigned index = 0; index < size; ++index) {
                    unsigned code = queue[index];
                    Perm permutation{};
                    for (unsigned slot = 0; slot < port_count; ++slot) {
                        permutation[slot] =
                            digits.ports[left_digit][perms[code][inv[slot]]];
                    }
                    image[left_digit][right_digit][code] =
                        perm_key(permutation);
                }
            }
        }
    }
};
inline constexpr Relative relative{};
struct CountKey {
    Key carry;
    unsigned point;
    bool operator==(const CountKey &) const = default;
};
struct CountHash {
    std::size_t operator()(const CountKey &key) const noexcept {
        return native::mix64(KeyHash{}(key.carry) ^ key.point);
    }
};
using CountTable = std::unordered_map<CountKey, U, CountHash>;
inline void add_count(U &total, U increment) {
    if (increment > std::numeric_limits<U>::max() - total) {
        throw std::overflow_error("Lucas count overflow");
    }
    total += increment;
}
} // namespace number_compiler::cf_lucas

#endif
#endif
