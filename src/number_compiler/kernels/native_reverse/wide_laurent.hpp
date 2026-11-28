#ifndef NUMBER_COMPILER_NATIVE_WIDE_LAURENT_HPP
#define NUMBER_COMPILER_NATIVE_WIDE_LAURENT_HPP
#include "causal_add.hpp"
#include "wide_moore.hpp"
#include <algorithm>
#include <bit>
#include <stdexcept>

// Fixed two-tick causal bands. Each spatial tile is a whole word of byte
// lanes (z=256), not a dense 19^b lookup. Corrections are exact modulo z^8;
// reconstructed endpoint lanes are in [0,18].
namespace causal_add::wide {
using U = std::uint64_t;
using Byte = std::uint8_t;
constexpr U ones = 0x0101010101010101ULL;
constexpr U mask(int n) {
    return n == 8 ? ~U(0) : (U(1) << static_cast<unsigned>(8 * n)) - 1;
}
constexpr U lane_ones(int n) { return ones & mask(n); }
inline U swap(U x) {
    x = ((x & 0x00ff00ff00ff00ffULL) << 8U) |
        ((x >> 8U) & 0x00ff00ff00ff00ffULL);
    x = ((x & 0x0000ffff0000ffffULL) << 16U) |
        ((x >> 16U) & 0x0000ffff0000ffffULL);
    return (x << 32U) | (x >> 32U);
}
inline U reflect(U x, int n) {
    return swap(x) >> static_cast<unsigned>(8 * (8 - n));
}
struct Banks {
    U generate, q;
};
inline Banks banks(U s, int n) {
    U ones_mask = lane_ones(n), hi = ones_mask << 7U;
    return {
        ((s + (118 * ones_mask)) & hi) >> 7U,
        ((s + (119 * ones_mask)) & hi) >> 7U,
    };
}
inline int c(int s, int a) { return (s + a) / 10; }
inline int d(int s, int a) { return (s + a) % 10; }
struct Carry {
    U in, out;
    int exit;
};
inline Carry sweep(Banks b, int n, int inlet) {
    // EQ bytes propagate ff+0, GT generates ff+1. The ordinary integer
    // addition chain applies (I-E*S)^-1 in one packed operation.
    U a = b.q * 255, v = a + b.generate + unsigned(inlet);
    U in = (v ^ a ^ b.generate) & lane_ones(n);
    int exit = n == 8 ? static_cast<int>(v < a)
                      : int((v >> static_cast<unsigned>(8 * n)) & 1U);
    return {
        in,
        (in >> 8U) | (U(exit) << static_cast<unsigned>(8 * (n - 1))),
        exit,
    };
}
inline Carry reverse_sweep(Banks b, int n, int inlet) {
    auto v = sweep({reflect(b.generate, n), reflect(b.q, n)}, n, inlet);
    U in = reflect(v.in, n);
    return {in, ((in << 8U) | unsigned(v.exit)) & mask(n), v.exit};
}
inline U correction(Carry a) { return a.in - (10 * a.out); }
// The existing Laurent consumer asks for mod lcm(7,198). Decimal powers
// repeat with period six after position zero; byte lanes evaluate by a
// three-level fixed radix reduction, not a digit-at-a-time loop.
constexpr std::uint64_t modulus = 1386;
inline U power10(std::size_t i) {
    constexpr U powers[] = {10, 100, 1000, 298, 208, 694};
    return (i != 0U) ? powers[(i - 1) % 6] : 1;
}
inline int mod(std::int64_t x) {
    constexpr auto ring = static_cast<std::int64_t>(modulus);
    return static_cast<int>(((x % ring) + ring) % ring);
}
inline U decimal(U x) {
    constexpr U m1 = 0x00ff00ff00ff00ffULL, m2 = 0x0000ffff0000ffffULL;
    x = (x & m1) + (10 * ((x >> 8U) & m1));
    x = (x & m2) + (100 * ((x >> 16U) & m2));
    return (x & 0xffffffffULL) + (10000 * (x >> 32U));
}
// A weighted band accumulates the two exact signed-position readouts
// without reducing each tile. The admitted Laurent source extent is
// <= 20,000 digits after growth. Each tile contributes < 2*10^11,
// so even a maximal band sum fits in a signed 64-bit word. The birth and
// accumulator seams reduce at the band boundary.
inline U weighted_raw(U low, U high, int n, std::size_t start,
                      std::size_t width) {
    return (decimal(low) * power10(start)) +
           (decimal(reflect(high, n)) *
            power10(width - start - static_cast<std::size_t>(n)));
}
struct Residues {
    U forward = 0, reverse = 0;
};
inline void add_weight(Residues &r, U lo, U hi, int n, std::size_t i,
                       std::size_t width) {
    const U a = power10(i);
    const U b = power10(width - i - static_cast<std::size_t>(n));
    r.forward += (decimal(lo) * a) + (decimal(reflect(hi, n)) * b);
    r.reverse += (decimal(hi) * a) + (decimal(reflect(lo, n)) * b);
}
inline void add_center(Residues &r, int digit, std::size_t pos) {
    if (digit >= 0) {
        const U x = static_cast<U>(digit) * power10(pos);
        r.forward += x;
        r.reverse += x;
    }
}
inline void add_birth(Residues &r, int birth, std::size_t width) {
    r.forward %= modulus;
    r.reverse %= modulus;
    if (birth != 0) {
        r.forward = (r.forward + power10(width)) % modulus;
        r.reverse = ((10 * r.reverse) + 1) % modulus;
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
    int after(std::size_t i, int forward) {
        const int center_fallback =
            center < 0 ? forward : static_cast<int>(center >= 5);
        if (certified) {
            int t = tags[i];
            return t < 2 ? t : center_fallback;
        }
        if (next <= i) {
            next = i + 1;
            for (; next < state.size(); ++next) {
                int n = int(std::min<std::size_t>(8, count - (8 * next)));
                U word = state[next], ones_mask = lane_ones(n);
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
inline moore::ID join_guarded(U s, int length, int born, int &a,
                              int &forward_carry, int &v, std::size_t i,
                              SourceInlet &guard, U &low, U &high, U &middle,
                              std::size_t width) {
    int n = full ? 8 : length;
    auto bank = banks(s, n);
    auto l = sweep(bank, n, a);
    a = l.exit;
    int b = guard.after(i, a);
    auto r = reverse_sweep(bank, n, b);
    U lo = (s + correction(l)) & mask(n), hi = (s + correction(r)) & mask(n);
    U mid = (lo + (born ? ((hi << 8U) | unsigned(v)) : hi)) & mask(n);
    v = int(hi >> static_cast<unsigned>(8 * (n - 1)));
    middle += weighted_raw(hi, lo, n, 8 * i, width);
    auto m = banks(mid, n);
    U reset = lane_ones(n) ^ (m.q ^ m.generate);
    moore::ID id = moore::from_banks(reset, m.generate, n);
    auto fwd = sweep(m, n, forward_carry);
    forward_carry = fwd.exit;
    low = (mid + correction(fwd)) & mask(n);
    high = (mid + correction(reverse_sweep(m, n, 0))) & mask(n);
    return id;
}
template <bool full>
inline void pull_guarded(moore::ID id, int length, int &inlet, U &high) {
    int n = full ? 8 : length;
    high = (high + (moore::deltas[moore::offset(n) + (id / 2)] &
                    (U(0) - unsigned(inlet)))) &
           mask(n);
    inlet = moore::exit(n, id, inlet);
}
inline int width_birth(const std::vector<U> &state, std::size_t count,
                       int center) {
    for (std::size_t i = 0; i < state.size(); ++i) {
        int n = int(std::min<std::size_t>(8, count - (8 * i)));
        auto bank = banks(state[i], n);
        U reset = lane_ones(n) ^ (bank.q ^ bank.generate);
        if (reset != 0U) {
            return static_cast<int>((bank.generate & (reset & (~reset + 1))) !=
                                    0);
        }
    }
    return static_cast<int>(center >= 5);
}
inline U load(const Byte *a, int n) {
    U s = 0;
    for (int j = 0; j < n; ++j) {
        s |= U(a[j]) << static_cast<unsigned>(8 * j);
    }
    return s;
}
inline void append(std::vector<U> &state, std::size_t &count, int s) {
    if (count % 8 == 0) {
        state.push_back(0);
    }
    state[count / 8] |= U(s) << static_cast<unsigned>(8 * (count % 8));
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
    for (std::size_t i = 0; i < count; i += 8) {
        state.push_back(
            load(source.data() + i, int(std::min<std::size_t>(8, count - i))));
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
            int a = 0, forward_carry = 0, v = 1, g2 = -1;
            U middle = 0;
            std::size_t whole = count / 8;
            int rem = static_cast<int>(count % 8);
            for (std::size_t i = 0; i < whole; ++i) {
                auto id = join_guarded<true>(state[i], 8, birth, a,
                                             forward_carry, v, i, guard, low[i],
                                             high[i], middle, width);
                ids[i] = id;
                if (g2 < 0 && !moore::transmits(8, id)) {
                    g2 = id % 2;
                }
            }
            if (rem != 0) {
                auto id = join_guarded<false>(
                    state[whole], rem, birth, a, forward_carry, v, whole, guard,
                    low[whole], high[whole], middle, width);
                ids[whole] = id;
                if (g2 < 0 && !moore::transmits(rem, id)) {
                    g2 = id % 2;
                }
            }
            int midcenter = center < 0 ? -1 : d(2 * center, a);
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
            int seam = extra ? midcenter + v : 0;
            if (birth != 0) {
                midcenter = center < 0 ? v : -1;
            }
            if (g2 < 0 && extra && seam != 9) {
                g2 = static_cast<int>(seam > 9);
            }
            if (g2 < 0) {
                g2 = static_cast<int>(midcenter >= 5);
            }
            int aextra = forward_carry;
            if (extra) {
                forward_carry = c(seam, forward_carry);
            }
            int r = midcenter < 0 ? forward_carry
                                  : static_cast<int>(midcenter >= 5);
            int inner = midcenter < 0 ? -1 : d(2 * midcenter, forward_carry),
                extraL = 0, extraR = 0;
            if (extra) {
                extraL = d(seam, aextra);
                extraR = d(seam, r);
                r = c(seam, r);
            }
            if (extra) {
                add_weight(endpoint, static_cast<U>(extraL),
                           static_cast<U>(extraR), 1, count,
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
                int n = (rem != 0) ? rem : 8;
                last =
                    int(high.back() >> static_cast<unsigned>(8 * (n - 1))) + r;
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
                added = extraL + ((g2 != 0) ? last : extraR);
            } else if ((g2 != 0) && inner >= 0) {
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
            auto certify = [&](std::size_t i, int n) {
                U s = state[i];
                if (added >= 0 && rem && i == whole) {
                    s |= U(added) << static_cast<unsigned>(8 * rem);
                    ++n;
                }
                tags[i] = Byte(nearest);
                U ones_mask = lane_ones(n),
                  reset = ((s ^ (9 * ones_mask)) + (127 * ones_mask)) &
                          (ones_mask << 7U);
                if (reset) {
                    nearest = ((s >> static_cast<unsigned>(
                                         std::countr_zero(reset) - 7)) &
                               255U) > 9;
                }
            };
            auto finish = [&]<bool born, bool full>(std::size_t i, int n) {
                n = full ? 8 : n;
                U h = high[i];
                pull_guarded<full>(ids[i], n, r, h);
                add_weight(endpoint, low[i], h, n, 8 * i,
                           width + static_cast<std::size_t>(birth));
                if constexpr (born) {
                    state[i] = (low[i] + (h << 8U)) & mask(n);
                    if (i + 1 < blocks) {
                        state[i + 1] += h >> 56U;
                        certify(i + 1, i + 1 == whole && rem ? rem : 8);
                    }
                    if (!i) {
                        state[i] += 1;
                        certify(i, n);
                    }
                } else {
                    state[i] = low[i] + h;
                    certify(i, n);
                }
            };
            if (g2 != 0) {
                if (rem != 0) {
                    finish.template operator()<true, false>(whole, rem);
                }
                for (std::size_t i = whole; i-- > 0;) {
                    finish.template operator()<true, true>(i, 8);
                }
            } else {
                if (rem != 0) {
                    finish.template operator()<false, false>(whole, rem);
                }
                for (std::size_t i = whole; i-- > 0;) {
                    finish.template operator()<false, true>(i, 8);
                }
            }
            tags_valid = true;
            outer_tag = nearest;
            if (r != g2) {
                throw std::logic_error("wide second birth guard mismatch");
            }
            add_birth(endpoint, r, width + static_cast<std::size_t>(birth));
            projection.first = mod(projection.first + int(endpoint.forward) -
                                   projection.reverse);
            projection.forward = static_cast<int>(endpoint.forward);
            projection.reverse = static_cast<int>(endpoint.reverse);
            if (extra) {
                append(state, count, extraL + ((r != 0) ? last : extraR));
                last = extraR;
            }
            if ((r != 0) && inner >= 0) {
                append(state, count, inner + last);
                center = -1;
            } else {
                {
                    center = (r != 0) ? last : inner;
                }
            }
            work.births += static_cast<U>(birth + r);
            ++work.bands;
            done += 2;
        } else {
            int a = 0;
            for (std::size_t i = 0; i < blocks; ++i) {
                int n = int(std::min<std::size_t>(8, count - (i * 8)));
                U s = state[i];
                auto v = sweep(banks(s, n), n, a);
                low[i] = (s + correction(v)) & mask(n);
                a = v.exit;
            }
            int b = center < 0 ? a : static_cast<int>(center >= 5),
                inner = center < 0 ? -1 : d(2 * center, a);
            for (std::size_t i = blocks; i-- > 0;) {
                int n = int(std::min<std::size_t>(8, count - (i * 8)));
                U s = state[i];
                auto v = reverse_sweep(banks(s, n), n, b);
                high[i] = (s + correction(v)) & mask(n);
                b = v.exit;
            }
            if (b != birth) {
                throw std::logic_error("wide last birth mismatch");
            }
            for (std::size_t i = 0; i < blocks; ++i) {
                add_weight(endpoint, low[i], high[i],
                           int(std::min<std::size_t>(8, count - (i * 8))),
                           8 * i, width);
            }
            add_center(endpoint, inner, count);
            add_birth(endpoint, birth, width);
            projection.second = mod(projection.second + int(endpoint.reverse) -
                                    projection.forward);
            projection.forward = static_cast<int>(endpoint.forward);
            projection.reverse = static_cast<int>(endpoint.reverse);
            int last = 1;
            for (std::size_t i = 0; i < blocks; ++i) {
                int n = int(std::min<std::size_t>(8, count - (i * 8)));
                U x = high[i];
                state[i] = (low[i] +
                            ((birth != 0) ? ((x << 8U) | unsigned(last)) : x)) &
                           mask(n);
                last = int(x >> static_cast<unsigned>(8 * (n - 1)));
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
