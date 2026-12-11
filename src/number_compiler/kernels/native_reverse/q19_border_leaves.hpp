#ifndef NUMBER_COMPILER_NATIVE_Q19_BORDER_LEAVES_HPP
#define NUMBER_COMPILER_NATIVE_Q19_BORDER_LEAVES_HPP

#include "../native_common/bitplane_word.hpp"
#include "pair_half_kick.hpp"

#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <type_traits>

namespace causal_add::border {
using bitplane_word::Word;
using Planes = std::array<Word, 5>;
using Id = std::uint32_t;
using bitplane_word::ones;
using bitplane_word::reverse_bits;

// One of K0, K1, or identity. Composition is in spatial order.
constexpr unsigned pass = 2;
constexpr unsigned apply(unsigned port_f, unsigned port_x) {
    return port_f == pass ? port_x : port_f;
}
constexpr unsigned then(unsigned port_a, unsigned port_b) {
    return port_b == pass ? port_a : port_b;
}
struct Bilateral {
    unsigned forward = pass, backward = pass;
};
constexpr Bilateral join(Bilateral port_a, Bilateral port_b) {
    return {
        then(port_a.forward, port_b.forward),
        then(port_b.backward, port_a.backward),
    };
}
inline Word reversed(Word port_w, unsigned port_n) {
    if (port_n == 0) {
        return 0;
    }
    return reverse_bits(port_w & ones(port_n)) >> (64U - port_n);
}
inline unsigned digit(const Planes &port_p, unsigned at) {
    unsigned port_v = 0;
    for (unsigned port_k = 0; port_k < 5; ++port_k) {
        port_v |= unsigned((port_p[port_k] >> at) & 1U) << port_k;
    }
    return port_v;
}
inline void put(Planes &port_p, unsigned at, unsigned port_v) {
    for (unsigned port_k = 0; port_k < 5; ++port_k) {
        port_p[port_k] |= Word((port_v >> port_k) & 1U) << at;
    }
}
inline Word greater(const Planes &port_p) {
    return port_p[4] | (port_p[3] & (port_p[1] | port_p[2]));
}
inline Word equal(const Planes &port_p) {
    return port_p[0] & ~port_p[1] & ~port_p[2] & port_p[3] & ~port_p[4];
}
inline Bilateral bilateral(const Planes &port_p, unsigned port_n) {
    const Word reset = ~equal(port_p) & ones(port_n), port_g = greater(port_p);
    if (reset == 0U) {
        return {};
    }
    return {
        unsigned((port_g >> unsigned(63 - std::countl_zero(reset))) & 1U),
        unsigned((port_g >> unsigned(std::countr_zero(reset))) & 1U),
    };
}
// Birth erases the reset sheet, but only after actual directed outgoing
// carries are selected.  The two skew EQ letters must remain distinct.
struct BirthMarker {
    int port_a, port_b;
};
constexpr BirthMarker birth_marker(unsigned port_s, unsigned port_f,
                                   unsigned port_b) {
    const int port_x = int(port_s) - (9 * int(port_f));
    const int delta = int(port_b) - int(port_f);
    return {port_x + delta, port_x - (10 * delta)};
}
// 9 is EQ, not the reset representative of zero.  Raw 18 represents
// marker 9.  For a reset-only constant marker the next interior is 2*x.
constexpr int reset_marker(unsigned port_s) {
    if (port_s == 9U) {
        return -1;
    }
    return int(port_s > 9U ? port_s - 9U : port_s);
}
inline Word coefficient_matches(const Planes &port_p, unsigned port_s) {
    Word match = ~Word{0};
    for (unsigned port_k = 0; port_k < 5; ++port_k) {
        match &= ((port_s & (1U << port_k)) != 0U) ? port_p[port_k]
                                                   : ~port_p[port_k];
    }
    return match;
}
inline Word reset_marker_matches(const Planes &port_p, unsigned port_x) {
    if (port_x == 0U) {
        return coefficient_matches(port_p, 0);
    }
    if (port_x == 9U) {
        return coefficient_matches(port_p, 18);
    }
    return coefficient_matches(port_p, port_x) |
           coefficient_matches(port_p, port_x + 9U);
}
// Complete correlated marker face for an already conditioned word. The
// fifth bit sign-extends -1; adjacent sums are exact in [0,18].
struct BirthFace {
    Planes port_a{}, port_b{};
};
inline BirthFace birth_face(const std::array<Word, 4> &base, Word port_g,
                            Word port_e, Word port_f, Word port_b, Word mask) {
    BirthFace out;
    Word carry = port_g;
    for (unsigned port_k = 0; port_k < 4; ++port_k) {
        const Word port_x = (base[port_k] ^ carry) & ~port_e & mask;
        out.port_a[port_k] = out.port_b[port_k] = port_x;
        carry &= base[port_k];
    }
    const Word skew_a = port_e & port_f & ~port_b,
               skew_b = port_e & port_b & ~port_f;
    out.port_a[0] |= port_e & ~port_b;
    out.port_b[0] |= port_e & ~port_f;
    out.port_a[1] |= port_e & (port_f ^ port_b);
    out.port_b[1] |= port_e & (port_f ^ port_b);
    out.port_a[2] |= skew_a;
    out.port_b[2] |= skew_b;
    out.port_a[3] |= port_e & ~(port_f & port_b);
    out.port_b[3] |= port_e & ~(port_f & port_b);
    out.port_a[4] = skew_a;
    out.port_b[4] = skew_b;
    return out;
}
inline Planes birth_output(const BirthFace &face, unsigned port_n,
                           unsigned first) {
    Planes output{};
    Word carry = 0;
    const Word mask = ones(port_n);
    for (unsigned port_k = 0; port_k < 5; ++port_k) {
        const Word port_a = face.port_a[port_k],
                   port_b = face.port_b[port_k] << 1U, port_x = port_a ^ port_b;
        output[port_k] =
            ((port_x ^ carry) & mask & ~Word{1}) | Word((first >> port_k) & 1U);
        carry = (port_a & port_b) | (port_x & carry);
    }
    return output;
}
// Complete directed carry and digit response at an admitted leaf. No prefix
// doubling; native binary addition supplies every carry-in bit.
struct Mark {
    std::array<Word, 4> low{}, high{};
    Word incoming_low = 0, incoming_high = 0;
    Word outgoing_low = 0, outgoing_high = 0;
};
struct LeafResponse {
    Planes output{};
    Mark mark{};
};
template <bool Marked = true>
inline std::conditional_t<Marked, LeafResponse, Planes>
leaf(const Planes &port_p, unsigned port_n, unsigned port_a, unsigned port_b,
     bool growth, unsigned prior) {
    const Word mask = ones(port_n), port_g = greater(port_p) & mask,
               port_e = equal(port_p) & mask;
    Word cin = (((port_g | port_e) + port_g + port_a) ^ port_e) & mask;
    const Word rg = reversed(port_g, port_n), re = reversed(port_e, port_n);
    Word back = reversed(((rg | re) + rg + port_b) ^ re, port_n);
    std::conditional_t<Marked, LeafResponse, Planes> response{};
    auto &output = [&]() -> Planes & {
        if constexpr (Marked) {
            return response.output;
        } else {
            return response;
        }
    }();
    if constexpr (Marked) {
        response.mark.incoming_low = cin;
        response.mark.incoming_high = back;
        response.mark.outgoing_low = port_g | (port_e & cin);
        response.mark.outgoing_high = port_g | (port_e & back);
    }
    const std::array<Word, 4> base{
        port_p[0],
        port_p[1] ^ port_g,
        port_p[2] ^ (~port_p[1] & port_g),
        port_p[3] ^ port_g ^ (~port_p[2] & ~port_p[1] & port_g),
    };
    const Word keep = ~(port_e & cin) & mask,
               keep_back = ~(port_e & back) & mask;
    // Marked recursive source actions use the normalized birth face, not
    // an intermediate decimal row. Keep exact digit/carry marks separately.
    // Unmarked SIMD leaves retain the equivalent lower-cost direct sum.
    if constexpr (Marked) {
        if (growth) {
            const auto face =
                birth_face(base, port_g, port_e, response.mark.outgoing_low,
                           response.mark.outgoing_high, mask);
            output = birth_output(
                face, port_n,
                unsigned(phase::digit(int(digit(port_p, 0)), int(port_a))) +
                    prior);
        }
    }
    Word sumcarry = 0;
    for (unsigned port_k = 0; port_k < 4; ++port_k) {
        const Word low = (base[port_k] ^ cin) & keep;
        const Word high = (base[port_k] ^ back) & keep_back;
        if constexpr (Marked) {
            response.mark.low[port_k] = low;
            response.mark.high[port_k] = high;
        }
        cin &= base[port_k];
        back &= base[port_k];
        if constexpr (Marked) {
            if (growth) {
                continue;
            }
        }
        const Word reflected =
            growth ? ((high << 1U) | ((prior >> port_k) & 1U)) & mask : high;
        const Word port_x = low ^ reflected;
        output[port_k] = port_x ^ sumcarry;
        sumcarry = (low & reflected) | (port_x & sumcarry);
    }
    if constexpr (Marked) {
        if (!growth) {
            output[4] = sumcarry;
        }
    } else {
        {
            output[4] = sumcarry;
        }
    }
    return response;
}
// A protected uniform interior is a closed local marked action. The
// nearest actual non-nine resets on both sides supply the two carry bits.
// No equality-nine run is admitted by this guard. The successor is even,
// hence remains a reset state. Growth only shifts the identical high digit.
struct UniformMark {
    unsigned carry, emitted, successor;
};
constexpr UniformMark uniform_mark(unsigned port_s) {
    const unsigned port_c = unsigned(port_s >= 10U),
                   port_d = (port_s + port_c) % 10U;
    return {port_c, port_d, 2U * port_d};
}
constexpr auto uniform_four = [] {
    std::array<unsigned, 19> out{};
    for (unsigned port_s = 0; port_s < 19; ++port_s) {
        if (port_s == 9U) {
            out[port_s] = 255;
            continue;
        }
        const auto port_a = uniform_mark(port_s).successor;
        const auto port_b = uniform_mark(port_a).successor;
        const auto port_c = uniform_mark(port_b).successor;
        out[port_s] = uniform_mark(port_c).successor;
    }
    return out;
}();
// Strong default admission: a uniform source, or a period within a native
// word whose cyclic interior has the same uniform successor for both growth
// alternatives. Check the entire acquired source, not an observed future.
// Arbitrary repeated grammars can still be exercised by the explicit audit
// mode; a repeat alone is not a safe performance prediction.
template <typename Read> unsigned uniformizing(Read read, std::size_t port_n) {
    if (port_n < 128) {
        return 0;
    }
    unsigned period = 0;
    for (unsigned port_p = 1; port_p <= 64; ++port_p) {
        bool matches = true;
        for (unsigned port_i = port_p; port_i < 128; ++port_i) {
            if (read(port_i) != read(port_i % port_p)) {
                matches = false;
                break;
            }
        }
        if (matches) {
            period = port_p;
            break;
        }
    }
    if (!period) {
        return 0;
    }
    if (period != 1) {
        std::array<unsigned, 64> lo{}, hi{};
        unsigned reset = 0;
        while (reset < period && read(reset) == 9) {
            ++reset;
        }
        if (reset == period) {
            return 0;
        }
        unsigned port_c = unsigned(read(reset) > 9);
        for (unsigned port_i = 1; port_i <= period; ++port_i) {
            const unsigned port_j = (reset + port_i) % period,
                           port_s = read(port_j);
            lo[port_j] = unsigned(phase::digit(int(port_s), int(port_c)));
            port_c = unsigned(phase::carry(int(port_s), int(port_c)));
        }
        port_c = unsigned(read(reset) > 9);
        for (unsigned port_i = 1; port_i <= period; ++port_i) {
            const unsigned port_j =
                               (reset + period - (port_i % period)) % period,
                           port_s = read(port_j);
            hi[port_j] = unsigned(phase::digit(int(port_s), int(port_c)));
            port_c = unsigned(phase::carry(int(port_s), int(port_c)));
        }
        const unsigned target = lo[0] + hi[0];
        if (target % 2U) {
            return 0;
        }
        for (unsigned port_i = 0; port_i < period; ++port_i) {
            if (lo[port_i] + hi[port_i] != target ||
                lo[port_i] + hi[(port_i + period - 1) % period] != target) {
                return 0;
            }
        }
    }
    for (std::size_t port_i = 128; port_i < port_n; ++port_i) {
        if (read(port_i) != read(port_i % period)) {
            return 0;
        }
    }
    return period;
}
} // namespace causal_add::border
#endif
