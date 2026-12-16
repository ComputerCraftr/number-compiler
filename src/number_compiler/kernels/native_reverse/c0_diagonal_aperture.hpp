#ifndef NUMBER_COMPILER_REV10_C0_DIAGONAL_APERTURE_HPP
#define NUMBER_COMPILER_REV10_C0_DIAGONAL_APERTURE_HPP

#include "diagonal_actions.hpp"
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <string_view>
#include <utility>
#include <vector>

namespace rev10::c0_diagonal {
// A tile face has two binary and two quinary wires. The 100 exact mixed
// radix ranks are the existing side-four atlas's identities. An all-free
// face has a single abstract identity; only a partially constrained face
// needs a fourteen-bit support record. Supports are may-sets: splitting
// output ports can enlarge them, never remove a physical continuation.
constexpr int radix(int phase) { return phase == 0 ? 5 : 2; }
constexpr int full_mask(int phase) { return (1 << radix(phase)) - 1; }
constexpr std::uint32_t unpack_rank(int rank, int phase) {
    std::uint32_t result = 0;
    for (int i = 0; i < 4; ++i) {
        const int r = radix((phase + i) & 1);
        result |= std::uint32_t{1} << (5 * i + rank % r);
        rank /= r;
    }
    return result;
}
constexpr std::uint32_t full_face(int phase) {
    std::uint32_t result = 0;
    for (int i = 0; i < 4; ++i) {
        result |= std::uint32_t(full_mask((phase + i) & 1)) << (5 * i);
    }
    return result;
}
inline int exact_rank(std::uint32_t face, int phase) {
    int result = 0;
    for (int i = 3; i >= 0; --i) {
        const auto mask = (face >> (5 * i)) & 31U;
        if (!std::has_single_bit(mask)) {
            return -1;
        }
        result = result * radix((phase + i) & 1) + std::countr_zero(mask);
    }
    return result;
}
constexpr std::uint16_t compact_support(std::uint32_t face, int phase) {
    std::uint16_t result = 0;
    int shift = 0;
    for (int i = 0; i < 4; ++i) {
        const int p = (phase + i) & 1;
        result |= std::uint16_t((face >> (5 * i)) & 31U) << shift;
        shift += radix(p);
    }
    return result;
}
constexpr std::uint32_t expand_support(std::uint16_t face, int phase) {
    std::uint32_t result = 0;
    int shift = 0;
    for (int i = 0; i < 4; ++i) {
        const int p = (phase + i) & 1;
        result |= std::uint32_t((face >> shift) & full_mask(p)) << (5 * i);
        shift += radix(p);
    }
    return result;
}
// The uncertain carry factor is eliminated over its two input supports,
// not by choosing one exterior digit. Use a finite table of support
// projections of the bijective 2r+h=5q+s relation. Each entry is computed
// by union (nonzero integer support), NOT XOR parity.
constexpr auto carry_support_table() {
    std::array<std::uint8_t, 128> table{};
    for (int r = 1; r < 32; ++r) {
        for (int h = 1; h < 4; ++h) {
            int q_mask = 0, s_mask = 0;
            for (int a = 0; a < 5; ++a) {
                for (int b = 0; b < 2; ++b) {
                    if (((r >> a) & (h >> b) & 1) != 0) {
                        const int z = 2 * a + b;
                        q_mask |= 1 << (z / 5);
                        s_mask |= 1 << (z % 5);
                    }
                }
            }
            table[std::size_t(r * 4 + h)] =
                static_cast<std::uint8_t>((q_mask << 5) | s_mask);
        }
    }
    return table;
}
inline constexpr auto CARRY_SUPPORT = carry_support_table();

struct Work {
    std::uint64_t tiles = 0, fringe = 0, free_tiles = 0, visits = 0;
    std::uint64_t reads = 0, writes = 0, represented = 0, charged = 0;
    std::uint64_t peak_bits = 0;
};
struct Result {
    std::vector<char> packed;
    Work work;
    bool refused = false;
};
struct Refused {};

// One in-place strip, not two chronological digit rows. The 464-byte
// arena holds live rank pairs at the front, selected output nibbles at
// the back. Eight 16-bit partial faces plus 32 bytes of live temporary
// arithmetic payload give the existing 4096-bit state bound. The atlas
// is the shared immutable native side-four table, not query state.
class Strip {
    static constexpr int arena_bytes = 464;
    static constexpr int exception_count = 8;
    static constexpr int free_code = 100;
    static constexpr int first_exception = 101;
    static constexpr int retained = 896;
    std::array<std::uint8_t, arena_bytes> arena{};
    std::array<std::uint16_t, exception_count> exceptions{};
    int live_lo = 0, live_hi = -1, base = 0;
    int output_bytes = 0;
    const std::string_view seed, support_table;
    const int last, count;
    const std::uint64_t limit;
    Work work;

    void charge(std::uint64_t amount) {
        if (amount > limit - work.charged) {
            throw Refused{};
        }
        work.charged += amount;
    }
    void room(int n) {
        if (n < 0 || 2 * n + output_bytes > arena_bytes) {
            throw Refused{};
        }
        // Reserve the complete arithmetic workspace, not just the number
        // of known ranks. Returned nibbles occupy this same arena.
        work.peak_bits = 4096;
    }
    int min_x(int diagonal) const {
        const int steps = std::max(0, diagonal / 2);
        return steps - steps / 2 - (steps % 2) * (seed[0] >= 5);
    }
    int width(int diagonal) const {
        return static_cast<int>(seed.size()) + std::max(0, diagonal / 2);
    }
    int exterior(int x, int y, bool north) const {
        const int t = x + y;
        // At a half-step the support can extend by one cell on the right.
        if (t < 0 || x < min_x(t) || x >= min_x(t) + width(t) + 1) {
            return 1;
        }
        return full_mask(north ? ((t & 1) ? 0 : 1) : ((t & 1) ? 1 : 0));
    }
    std::uint32_t outside_face(int x, int y, bool north) const {
        std::uint32_t out = 0;
        for (int i = 0; i < 4; ++i) {
            out |= std::uint32_t(exterior(x + (north ? i : 0),
                                          y + (north ? 0 : i), north))
                   << (5 * i);
        }
        return out;
    }
    std::uint32_t decode(std::uint8_t code, int phase) const {
        if (code < free_code) {
            return unpack_rank(code, phase);
        }
        if (code == free_code) {
            return full_face(phase);
        }
        const int index = code - first_exception;
        if (index >= exception_count || exceptions[std::size_t(index)] == 0) {
            throw std::logic_error("invalid C0 partial face");
        }
        return expand_support(exceptions[std::size_t(index)], phase);
    }
    void release(std::uint8_t code) {
        if (code >= first_exception) {
            exceptions[std::size_t(code - first_exception)] = 0;
        }
    }
    std::uint8_t encode(std::uint32_t mask, int phase) {
        const int rank = exact_rank(mask, phase);
        if (rank >= 0) {
            return static_cast<std::uint8_t>(rank);
        }
        if (mask == full_face(phase)) {
            return free_code;
        }
        for (int i = 0; i < exception_count; ++i) {
            if (exceptions[std::size_t(i)] == 0) {
                exceptions[std::size_t(i)] = compact_support(mask, phase);
                return static_cast<std::uint8_t>(first_exception + i);
            }
        }
        throw Refused{};
    }
    void capture(int x, std::uint32_t e, std::uint32_t n) {
        const int j = x - min_x(last);
        if (j < 0 || j >= count) {
            return;
        }
        if (!std::has_single_bit(e) || !std::has_single_bit(n)) {
            throw Refused{};
        }
        const auto digit = std::countr_zero(e) + 5 * std::countr_zero(n);
        if (digit >= 10) {
            throw std::logic_error("invalid C0 selected digit");
        }
        charge(1);
        auto &byte = arena[std::size_t(arena_bytes - 1 - j / 2)];
        const int shift = 4 * (j & 1);
        if (((byte >> shift) & 15) != 15) {
            throw std::logic_error("duplicate C0 selected digit");
        }
        byte = static_cast<std::uint8_t>((byte & ~(15 << shift)) |
                                         (digit << shift));
    }
    bool interior(int x, int y) const {
        const int a = x + y, b = a + 6;
        return a > 0 && b < last && x >= min_x(b) &&
               x + 3 < min_x(a) + std::min(retained, width(a) + 1);
    }
    std::pair<int, int> atlas_ranks(int west, int south) {
        charge(1);
        ++work.tiles;
        work.represented += 16;
        // Chart 1 has a binary west inlet and a quinary south inlet.
        const auto packed = packed_rectangle<4, 4, 1>(west, south);
        return {int(packed & RANK_MASK), int(packed >> 16U)};
    }
    void tile(int x, int y, std::uint32_t &w, std::uint32_t &s) {
        const int a = x + y;
        if (interior(x, y)) {
            const int wr = exact_rank(w, 1), sr = exact_rank(s, 0);
            if (wr >= 0 && sr >= 0) {
                const auto [east, north] = atlas_ranks(wr, sr);
                w = unpack_rank(east, 1);
                s = unpack_rank(north, 0);
                return;
            }
            if (w == full_face(1) && s == full_face(0)) {
                charge(1);
                ++work.free_tiles;
                return;
            }
        }
        // Only fringe squares with partially constrained faces open the
        // local factors. The two support projections share the same gate.
        std::array<std::uint8_t, 4> south{};
        for (int j = 0; j < 4; ++j) {
            south[std::size_t(j)] =
                static_cast<std::uint8_t>((s >> (5 * j)) & 31U);
        }
        std::uint32_t east = 0;
        for (int i = 0; i < 4; ++i) {
            int e = int((w >> (5 * i)) & 31U);
            for (int j = 0; j < 4; ++j) {
                const int xx = x + j, t = a + i + j;
                const int p = (t & 1) ? 0 : 1;
                auto &n = south[std::size_t(j)];
                if (t < 0 || xx < min_x(t) || xx >= min_x(t) + width(t) + 1) {
                    e = 1;
                    n = 1;
                } else if (t == 0) {
                    const int d = xx < static_cast<int>(seed.size())
                                      ? seed[std::size_t(xx)]
                                      : 0;
                    e = 1 << (d % 5);
                    n = static_cast<std::uint8_t>(1 << (d / 5));
                } else if (xx >= min_x(t) + retained || t > last) {
                    e = full_mask(p ^ 1);
                    n = static_cast<std::uint8_t>(full_mask(p));
                } else {
                    charge(1);
                    ++work.fringe;
                    ++work.represented;
                    if (e <= 0 || e > full_mask(p) || n == 0 ||
                        n > full_mask(p ^ 1)) {
                        throw std::logic_error("invalid C0 carry factor inlet");
                    }
                    const auto support = static_cast<std::uint8_t>(
                        support_table[std::size_t(p ? 4 * n + e : 4 * e + n)]);
                    e = p ? support & 31 : support >> 5;
                    n = static_cast<std::uint8_t>(p ? support >> 5
                                                    : support & 31);
                }
                if (t == last) {
                    capture(xx, std::uint32_t(e), n);
                }
            }
            // No later demand consumes a face beyond the final diagonal.
            if (a + i + 3 >= last) {
                e = 1;
            }
            east |= std::uint32_t(e) << (5 * i);
        }
        w = east;
        s = 0;
        for (int j = 0; j < 4; ++j) {
            s |= std::uint32_t(a + j + 3 >= last ? 1 : south[std::size_t(j)])
                 << (5 * j);
        }
    }
    void wave(int k) {
        const int a = 4 * k - 8, b = a + 6;
        const int lo = std::max(0, (min_x(a) - 3) / 4);
        int hi =
            std::min(k, (min_x(b) + std::min(retained, width(b) + 1) + 3) / 4);
        // A discarded all-free suffix cannot produce a constrained face
        // until the information from its immediate western neighbor arrives.
        if (width(a) > retained + 8 && live_hi >= live_lo) {
            hi = std::min(hi, live_hi + 1);
        }
        if (b >= last) {
            hi = std::min(hi, (min_x(last) + count - 1) / 4);
        }
        if (lo < live_lo || lo > hi) {
            throw Refused{};
        }
        const int old_count = std::max(0, live_hi - live_lo + 1);
        const int shift = std::min(old_count, lo - live_lo);
        const bool saved = shift > 0 && lo - 1 <= live_hi;
        std::uint32_t west =
            saved ? decode(arena[std::size_t(2 * (base + shift - 1))], 1) : 0;
        if (saved) {
            charge(1);
            ++work.reads;
        }
        // Discard ranks beyond the requested final diagonal before placing
        // its output nibbles. Shift at most one tile in the normal chart.
        const int keep = std::max(0, std::min(live_hi, hi) - lo + 1);
        for (int i = 0; i < shift; ++i) {
            release(arena[std::size_t(2 * (base + i))]);
            release(arena[std::size_t(2 * (base + i) + 1)]);
        }
        for (int i = shift + keep; i < old_count; ++i) {
            release(arena[std::size_t(2 * (base + i))]);
            release(arena[std::size_t(2 * (base + i) + 1)]);
        }
        base += shift;
        const bool opening_output = b >= last && output_bytes == 0;
        if (opening_output) {
            output_bytes = (count + 1) / 2;
        }
        room(hi - lo + 1);
        // Slide the logical origin without moving ranks on each wave.
        // Compact only when the bounded arena would run out of space.
        if (2 * (base + hi - lo + 1) + output_bytes > arena_bytes) {
            charge(std::uint64_t(4 * keep));
            work.reads += std::uint64_t(2 * keep);
            work.writes += std::uint64_t(2 * keep);
            std::move(arena.begin() + 2 * base,
                      arena.begin() + 2 * (base + keep), arena.begin());
            base = 0;
        }
        if (opening_output) {
            charge(std::uint64_t(output_bytes));
            std::fill(arena.end() - output_bytes, arena.end(),
                      std::uint8_t{255});
        }
        // Descending tile order: the west input and the south input still
        // belong to the previous antidiagonal. Outgoing ranks overwrite
        // consumed inputs. No chronology-indexed response is retained.
        for (int i = hi; i >= lo; --i) {
            charge(1);
            ++work.visits;
            const int x = 4 * i, y = -8 + 4 * (k - i), j = i - lo;
            if (j > 0 && j < keep && interior(x, y)) {
                const auto west_code = arena[std::size_t(2 * (base + j - 1))];
                const auto south_code = arena[std::size_t(2 * (base + j) + 1)];
                if (west_code < free_code && south_code < free_code) {
                    charge(1);
                    ++work.reads;
                    charge(1);
                    ++work.reads;
                    release(arena[std::size_t(2 * (base + j))]);
                    release(arena[std::size_t(2 * (base + j) + 1)]);
                    const auto [east, north] =
                        atlas_ranks(west_code, south_code);
                    charge(2);
                    work.writes += 2;
                    arena[std::size_t(2 * (base + j))] =
                        static_cast<std::uint8_t>(east);
                    arena[std::size_t(2 * (base + j) + 1)] =
                        static_cast<std::uint8_t>(north);
                    continue;
                }
            }
            std::uint32_t w, s;
            if (j > 0 && j - 1 < keep) {
                charge(1);
                ++work.reads;
                w = decode(arena[std::size_t(2 * (base + j - 1))], 1);
            } else {
                w = j == 0 && saved ? west : outside_face(x - 1, y, false);
            }
            if (j < keep) {
                charge(1);
                ++work.reads;
                s = decode(arena[std::size_t(2 * (base + j) + 1)], 0);
                release(arena[std::size_t(2 * (base + j))]);
                release(arena[std::size_t(2 * (base + j) + 1)]);
            } else {
                s = outside_face(x, y - 1, true);
            }
            tile(x, y, w, s);
            charge(2);
            work.writes += 2;
            arena[std::size_t(2 * (base + j))] = encode(w, 1);
            arena[std::size_t(2 * (base + j) + 1)] = encode(s, 0);
        }
        live_lo = lo;
        live_hi = hi;
        while (live_hi >= lo &&
               arena[std::size_t(2 * (base + live_hi - lo))] == free_code &&
               arena[std::size_t(2 * (base + live_hi - lo) + 1)] == free_code) {
            charge(1);
            --live_hi;
        }
    }

  public:
    Strip(std::string_view source, std::string_view support, int ticks,
          int size, std::uint64_t cap)
        : seed(source), support_table(support), last(ticks), count(size),
          limit(cap) {}
    Result run() {
        Result result;
        try {
            charge(128); // validation of the compiled local relation
            for (int k = 0; 4 * k - 8 <= last; ++k) {
                wave(k);
            }
            for (int j = 0; j < count; ++j) {
                if (((arena[std::size_t(arena_bytes - 1 - j / 2)] >>
                      (4 * (j & 1))) &
                     15) > 9) {
                    throw Refused{};
                }
            }
            charge(static_cast<std::uint64_t>(count));
            // Live faces are dead now; the only surviving payload is the
            // immutable selected inlet. Both packed copies fit the bound.
            result.packed.reserve(std::size_t(output_bytes));
            for (int j = 0; j < output_bytes; ++j) {
                auto byte = arena[std::size_t(arena_bytes - 1 - j)];
                if (j == output_bytes - 1 && count % 2) {
                    byte &= 15;
                }
                result.packed.push_back(static_cast<char>(byte));
            }
        } catch (const Refused &) {
            result.packed.clear();
            result.refused = true;
        }
        result.work = work;
        return result;
    }
};

inline Result issue(std::string_view seed, std::string_view support, int ticks,
                    int count, std::uint64_t cap) {
    // Only the authenticated C0 seed entry, and the one following even
    // entry, use this physical width/support chart. No arbitrary seed is
    // admitted on the basis of its edge digits or clock alone.
    if (seed.size() != 5 ||
        (seed != std::string_view("\x02\x04\x03\x07\x01", 5) &&
         seed != std::string_view("\x02\x04\x07\x08\x04", 5)) ||
        ticks < 8 || ticks > 16384 || ticks % 2 || count < 1 || count > 436 ||
        count > 5 + ticks / 2 || cap > 8388608 ||
        support.size() != CARRY_SUPPORT.size() ||
        !std::equal(support.begin(), support.end(), CARRY_SUPPORT.begin(),
                    [](char a, std::uint8_t b) {
                        return static_cast<std::uint8_t>(a) == b;
                    })) {
        throw std::invalid_argument("invalid C0 diagonal source extent");
    }
    return Strip(seed, support, ticks, count, cap).run();
}
} // namespace rev10::c0_diagonal
#endif
