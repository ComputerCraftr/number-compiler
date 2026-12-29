#ifndef NUMBER_COMPILER_REV10_C0_DIAGONAL_APERTURE_HPP
#define NUMBER_COMPILER_REV10_C0_DIAGONAL_APERTURE_HPP

#include "diagonal_actions.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <stdexcept>
#include <string_view>
#include <utility>
#include <vector>

namespace reflected_multiply::c0_diagonal {
constexpr int kDiagonalByteLimit = 8388608;
constexpr int kDiagonalQuinary = 5;
constexpr int kDiagonalClockLimit = 436;
constexpr int kDiagonalCellLimit = 16384;
constexpr int kDiagonalByteCount = 8;
constexpr unsigned kDiagonalNibbleMask = 15U;
constexpr int kDiagonalDecimalLast = 9;
constexpr int kDiagonalLookupRows = 128;
constexpr int kDiagonalByteValue = 255;
constexpr unsigned kDiagonalRankMask = 31U;
constexpr unsigned kDiagonalRankBits = 5U;
constexpr unsigned kDiagonalHalfShift = 16U;
constexpr int kDiagonalNibbleStates = 16;
constexpr int kDiagonalNibbleValue = 15;
constexpr int kDiagonalDecimalBase = 10;
constexpr int kDiagonalLookupCells = 4096;
constexpr int kDiagonalRankStates = 32;
constexpr std::size_t index_of(int value) {
    return static_cast<std::size_t>(value);
}
constexpr unsigned bits_of(int value) { return static_cast<unsigned>(value); }
constexpr std::uint64_t count_of(int value) {
    return static_cast<std::uint64_t>(value);
}
// A tile face has two binary and two quinary wires. The 100 exact mixed
// radix ranks are the existing side-four atlas's identities. An all-free
// face has a single abstract identity; only a partially constrained face
// needs a fourteen-bit support record. Supports are may-sets: splitting
// output ports can enlarge them, never remove a physical continuation.
constexpr int radix(int phase) { return phase == 0 ? kDiagonalQuinary : 2; }
constexpr int full_mask(int phase) {
    return static_cast<int>((1U << static_cast<unsigned>(radix(phase))) - 1U);
}
struct RankInput {
    int rank;
    int phase;
};
constexpr std::uint32_t unpack_rank(RankInput input) {
    auto [rank, phase] = input;
    std::uint32_t result = 0;
    for (int index = 0; index < 4; ++index) {
        const int radix_value = radix((phase + index) % 2);
        result |= std::uint32_t{1}
                  << bits_of((kDiagonalQuinary * index) + (rank % radix_value));
        rank /= radix_value;
    }
    return result;
}
constexpr std::uint32_t full_face(int phase) {
    std::uint32_t result = 0;
    for (int index = 0; index < 4; ++index) {
        result |= std::uint32_t(full_mask((phase + index) % 2))
                  << bits_of(kDiagonalQuinary * index);
    }
    return result;
}
struct ExactInput {
    std::uint32_t face;
    int phase;
};
inline int exact_rank(ExactInput input) {
    const auto &[face, phase] = input;
    int result = 0;
    for (int index = 3; index >= 0; --index) {
        const auto mask = (face >> bits_of(5 * index)) & 31U;
        if (!std::has_single_bit(mask)) {
            return -1;
        }
        result = (result * radix((phase + index) % 2)) + std::countr_zero(mask);
    }
    return result;
}
constexpr std::uint16_t compact_support(ExactInput input) {
    const auto &[face, phase] = input;
    std::uint16_t result = 0;
    int shift = 0;
    for (int index = 0; index < 4; ++index) {
        const int phase_value = (phase + index) % 2;
        result = static_cast<std::uint16_t>(
            result |
            ((face >> bits_of(kDiagonalQuinary * index) & kDiagonalRankMask)
             << bits_of(shift)));
        shift += radix(phase_value);
    }
    return result;
}
struct ExpandInput {
    std::uint16_t face;
    int phase;
};
constexpr std::uint32_t expand_support(ExpandInput input) {
    const auto &[face, phase] = input;
    std::uint32_t result = 0;
    int shift = 0;
    for (int index = 0; index < 4; ++index) {
        const int phase_value = (phase + index) % 2;
        result |=
            std::uint32_t((static_cast<std::uint32_t>(face) >> bits_of(shift)) &
                          bits_of(full_mask(phase_value)))
            << bits_of(kDiagonalQuinary * index);
        shift += radix(phase_value);
    }
    return result;
}
// The uncertain carry factor is eliminated over its two input supports,
// not by choosing one exterior digit. Use a finite table of support
// projections of the bijective 2r+h=5q+s relation. Each entry is computed
// by union (nonzero integer support), NOT XOR parity.
constexpr auto carry_support_table() {
    std::array<std::uint8_t, kDiagonalLookupRows> table{};
    for (unsigned radix_value = 1; radix_value < kDiagonalRankStates;
         ++radix_value) {
        for (unsigned high_value = 1; high_value < 4; ++high_value) {
            unsigned q_mask = 0;
            unsigned s_mask = 0;
            for (unsigned first = 0; first < kDiagonalQuinary; ++first) {
                for (unsigned second = 0; second < 2; ++second) {
                    if (((radix_value >> first) & (high_value >> second) &
                         1U) != 0) {
                        const unsigned digit_value = (2U * first) + second;
                        q_mask |= 1U << (digit_value / kDiagonalQuinary);
                        s_mask |= 1U << (digit_value % kDiagonalQuinary);
                    }
                }
            }
            table[(static_cast<std::size_t>(radix_value) * 4U) + high_value] =
                static_cast<std::uint8_t>((q_mask << kDiagonalRankBits) |
                                          s_mask);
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
struct Refused : std::exception {};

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
    void room(int north_support) {
        if (north_support < 0 ||
            (2 * north_support) + output_bytes > arena_bytes) {
            throw Refused{};
        }
        // Reserve the complete arithmetic workspace, not just the number
        // of known ranks. Returned nibbles occupy this same arena.
        work.peak_bits = kDiagonalLookupCells;
    }
    int min_x(int diagonal) const {
        const int steps = std::max(0, diagonal / 2);
        return steps - (steps / 2) -
               ((steps % 2) * static_cast<int>(seed[0] >= kDiagonalQuinary));
    }
    int width(int diagonal) const {
        return static_cast<int>(seed.size()) + std::max(0, diagonal / 2);
    }
    int exterior(int coord_x, int coord_y, bool north) const {
        const int tick = coord_x + coord_y;
        // At a half-step the support can extend by one cell on the right.
        if (tick < 0 || coord_x < min_x(tick) ||
            coord_x >= min_x(tick) + width(tick) + 1) {
            return 1;
        }
        return full_mask(north == ((tick % 2) != 0) ? 0 : 1);
    }
    std::uint32_t outside_face(int coord_x, int coord_y, bool north) const {
        std::uint32_t out = 0;
        for (int index = 0; index < 4; ++index) {
            out |= std::uint32_t(exterior(coord_x + (north ? index : 0),
                                          coord_y + (north ? 0 : index), north))
                   << bits_of(kDiagonalQuinary * index);
        }
        return out;
    }
    std::uint32_t decode(std::uint8_t code, int phase) const {
        if (code < free_code) {
            return unpack_rank({code, phase});
        }
        if (code == free_code) {
            return full_face(phase);
        }
        const int index = code - first_exception;
        if (index >= exception_count || exceptions[index_of(index)] == 0) {
            throw std::logic_error("invalid C0 partial face");
        }
        return expand_support({exceptions[index_of(index)], phase});
    }
    void release(std::uint8_t code) {
        if (code >= first_exception) {
            exceptions[index_of(code - first_exception)] = 0;
        }
    }
    std::uint8_t encode(std::uint32_t mask, int phase) {
        const int rank = exact_rank({mask, phase});
        if (rank >= 0) {
            return static_cast<std::uint8_t>(rank);
        }
        if (mask == full_face(phase)) {
            return free_code;
        }
        for (int index = 0; index < exception_count; ++index) {
            if (exceptions[index_of(index)] == 0) {
                exceptions[index_of(index)] = compact_support({mask, phase});
                return static_cast<std::uint8_t>(first_exception + index);
            }
        }
        throw Refused{};
    }
    struct CaptureInput {
        int coord_x;
        std::uint32_t east_support;
        std::uint32_t north_support;
    };
    void capture(CaptureInput input) {
        const auto &[coord_x, east_support, north_support] = input;
        const int column = coord_x - min_x(last);
        if (column < 0 || column >= count) {
            return;
        }
        if (!std::has_single_bit(east_support) ||
            !std::has_single_bit(north_support)) {
            throw Refused{};
        }
        const auto digit = std::countr_zero(east_support) +
                           (5 * std::countr_zero(north_support));
        if (digit >= kDiagonalDecimalBase) {
            throw std::logic_error("invalid C0 selected digit");
        }
        charge(1);
        auto &byte = arena[index_of(arena_bytes - 1 - (column / 2))];
        const unsigned shift = bits_of(4 * (column % 2));
        if (((static_cast<unsigned>(byte) >> shift) & kDiagonalNibbleMask) !=
            kDiagonalNibbleValue) {
            throw std::logic_error("duplicate C0 selected digit");
        }
        byte = static_cast<std::uint8_t>(
            (static_cast<unsigned>(byte) & ~(kDiagonalNibbleMask << shift)) |
            (bits_of(digit) << shift));
    }
    bool interior(int coord_x, int coord_y) const {
        const int first = coord_x + coord_y;
        const int second = first + 6;
        return first > 0 && second < last && coord_x >= min_x(second) &&
               coord_x + 3 <
                   min_x(first) + std::min(retained, width(first) + 1);
    }
    std::pair<int, int> atlas_ranks(int west, int south) {
        charge(1);
        ++work.tiles;
        work.represented += kDiagonalNibbleStates;
        // Chart 1 has a binary west inlet and a quinary south inlet.
        const auto packed = packed_rectangle<4, 4, 1>(west, south);
        return {int(packed & RANK_MASK), int(packed >> kDiagonalHalfShift)};
    }
    struct CellInput {
        int coord_x;
        int first;
        int index;
        int column;
        int &east_support;
        std::array<std::uint8_t, 4> &south;
    };
    void tile_cell(CellInput input) {
        const auto &[coord_x, first, index, column, east_support, south] =
            input;
        const int xx = coord_x + column;
        const int tick = first + index + column;
        const int phase_value = ((tick % 2) != 0) ? 0 : 1;
        auto &north_support = south[index_of(column)];
        if (tick < 0 || xx < min_x(tick) ||
            xx >= min_x(tick) + width(tick) + 1) {
            east_support = 1;
            north_support = 1;
        } else if (tick == 0) {
            const int digit =
                xx < static_cast<int>(seed.size()) ? seed[index_of(xx)] : 0;
            east_support =
                static_cast<int>(1U << bits_of(digit % kDiagonalQuinary));
            north_support = static_cast<std::uint8_t>(
                1U << bits_of(digit / kDiagonalQuinary));
        } else if (xx >= min_x(tick) + retained || tick > last) {
            east_support = full_mask(1 - phase_value);
            north_support = static_cast<std::uint8_t>(full_mask(phase_value));
        } else {
            charge(1);
            ++work.fringe;
            ++work.represented;
            if (east_support <= 0 || east_support > full_mask(phase_value) ||
                north_support == 0 ||
                north_support > full_mask(1 - phase_value)) {
                throw std::logic_error("invalid C0 carry factor inlet");
            }
            const auto support =
                static_cast<unsigned char>(support_table[index_of(
                    (phase_value != 0) ? (4 * north_support) + east_support
                                       : (4 * east_support) + north_support)]);
            east_support = static_cast<int>((phase_value != 0)
                                                ? support & kDiagonalRankMask
                                                : support >> kDiagonalRankBits);
            north_support = static_cast<std::uint8_t>(
                (phase_value != 0) ? support >> kDiagonalRankBits
                                   : support & kDiagonalRankMask);
        }
        if (tick == last) {
            capture({xx, std::uint32_t(east_support), north_support});
        }
    }
    void tile(int coord_x, int coord_y, std::uint32_t &west_support,
              std::uint32_t &south_support) {
        const int first = coord_x + coord_y;
        if (interior(coord_x, coord_y)) {
            const int wr = exact_rank({west_support, 1});
            const int sr = exact_rank({south_support, 0});
            if (wr >= 0 && sr >= 0) {
                const auto [east, north] = atlas_ranks(wr, sr);
                west_support = unpack_rank({east, 1});
                south_support = unpack_rank({north, 0});
                return;
            }
            if (west_support == full_face(1) && south_support == full_face(0)) {
                charge(1);
                ++work.free_tiles;
                return;
            }
        }
        // Only fringe squares with partially constrained faces open the
        // local factors. The two support projections share the same gate.
        std::array<std::uint8_t, 4> south{};
        for (int column = 0; column < 4; ++column) {
            south[index_of(column)] = static_cast<std::uint8_t>(
                (south_support >> bits_of(kDiagonalQuinary * column)) &
                kDiagonalRankMask);
        }
        std::uint32_t east = 0;
        for (int index = 0; index < 4; ++index) {
            int east_support =
                int((west_support >> bits_of(kDiagonalQuinary * index)) &
                    kDiagonalRankMask);
            for (int column = 0; column < 4; ++column) {
                tile_cell({coord_x, first, index, column, east_support, south});
            }
            // No later demand consumes a face beyond the final diagonal.
            if (first + index + 3 >= last) {
                east_support = 1;
            }
            east |= std::uint32_t(east_support)
                    << bits_of(kDiagonalQuinary * index);
        }
        west_support = east;
        south_support = 0;
        for (int column = 0; column < 4; ++column) {
            south_support |= std::uint32_t(first + column + 3 >= last
                                               ? 1
                                               : south[index_of(column)])
                             << bits_of(kDiagonalQuinary * column);
        }
    }
    struct WaveTiles {
        int slot_index;
        int hi;
        int lo;
        int keep;
        bool saved;
        std::uint32_t west;
    };
    void wave_tiles(WaveTiles input) {
        const auto &[slot_index, hi, lo, keep, saved, west] = input;
        for (int index = hi; index >= lo; --index) {
            charge(1);
            ++work.visits;
            const int coord_x = 4 * index;
            const int coord_y = -8 + (4 * (slot_index - index));
            const int column = index - lo;
            if (column > 0 && column < keep && interior(coord_x, coord_y)) {
                const auto west_code = arena[index_of(2 * (base + column - 1))];
                const auto south_code =
                    arena[index_of((2 * (base + column)) + 1)];
                if (west_code < free_code && south_code < free_code) {
                    charge(1);
                    ++work.reads;
                    charge(1);
                    ++work.reads;
                    release(arena[index_of(2 * (base + column))]);
                    release(arena[index_of((2 * (base + column)) + 1)]);
                    const auto [east, north] =
                        atlas_ranks(west_code, south_code);
                    charge(2);
                    work.writes += 2;
                    arena[index_of(2 * (base + column))] =
                        static_cast<std::uint8_t>(east);
                    arena[index_of((2 * (base + column)) + 1)] =
                        static_cast<std::uint8_t>(north);
                    continue;
                }
            }
            std::uint32_t west_support;
            std::uint32_t south_support;
            if (column > 0 && column - 1 < keep) {
                charge(1);
                ++work.reads;
                west_support =
                    decode(arena[index_of(2 * (base + column - 1))], 1);
            } else {
                west_support = column == 0 && saved
                                   ? west
                                   : outside_face(coord_x - 1, coord_y, false);
            }
            if (column < keep) {
                charge(1);
                ++work.reads;
                south_support =
                    decode(arena[index_of((2 * (base + column)) + 1)], 0);
                release(arena[index_of(2 * (base + column))]);
                release(arena[index_of((2 * (base + column)) + 1)]);
            } else {
                south_support = outside_face(coord_x, coord_y - 1, true);
            }
            tile(coord_x, coord_y, west_support, south_support);
            charge(2);
            work.writes += 2;
            arena[index_of(2 * (base + column))] = encode(west_support, 1);
            arena[index_of((2 * (base + column)) + 1)] =
                encode(south_support, 0);
        }
    }
    void wave(int slot_index) {
        const int first = (4 * slot_index) - 8;
        const int second = first + 6;
        const int lo = std::max(0, (min_x(first) - 3) / 4);
        int hi = std::min(
            slot_index,
            (min_x(second) + std::min(retained, width(second) + 1) + 3) / 4);
        // A discarded all-free suffix cannot produce a constrained face
        // until the information from its immediate western neighbor arrives.
        if (width(first) > retained + kDiagonalByteCount &&
            live_hi >= live_lo) {
            hi = std::min(hi, live_hi + 1);
        }
        if (second >= last) {
            hi = std::min(hi, (min_x(last) + count - 1) / 4);
        }
        if (lo < live_lo || lo > hi) {
            throw Refused{};
        }
        const int old_count = std::max(0, live_hi - live_lo + 1);
        const int shift = std::min(old_count, lo - live_lo);
        const bool saved = shift > 0 && lo - 1 <= live_hi;
        std::uint32_t west =
            saved ? decode(arena[index_of(2 * (base + shift - 1))], 1) : 0;
        if (saved) {
            charge(1);
            ++work.reads;
        }
        // Discard ranks beyond the requested final diagonal before placing
        // its output nibbles. Shift at most one tile in the normal chart.
        const int keep = std::max(0, std::min(live_hi, hi) - lo + 1);
        for (int index = 0; index < shift; ++index) {
            release(arena[index_of(2 * (base + index))]);
            release(arena[index_of((2 * (base + index)) + 1)]);
        }
        for (int index = shift + keep; index < old_count; ++index) {
            release(arena[index_of(2 * (base + index))]);
            release(arena[index_of((2 * (base + index)) + 1)]);
        }
        base += shift;
        const bool opening_output = second >= last && output_bytes == 0;
        if (opening_output) {
            output_bytes = (count + 1) / 2;
        }
        room(hi - lo + 1);
        // Slide the logical origin without moving ranks on each wave.
        // Compact only when the bounded arena would run out of space.
        if ((2 * (base + hi - lo + 1)) + output_bytes > arena_bytes) {
            charge(count_of(4 * keep));
            work.reads += std::uint64_t(2 * keep);
            work.writes += std::uint64_t(2 * keep);
            std::move(arena.begin() + (2 * static_cast<std::ptrdiff_t>(base)),
                      arena.begin() +
                          (2 * static_cast<std::ptrdiff_t>(base + keep)),
                      arena.begin());
            base = 0;
        }
        if (opening_output) {
            charge(std::uint64_t(output_bytes));
            std::fill(arena.end() - output_bytes, arena.end(),
                      std::uint8_t{kDiagonalByteValue});
        }
        // Descending tile order: the west input and the south input still
        // belong to the previous antidiagonal. Outgoing ranks overwrite
        // consumed inputs. No chronology-indexed response is retained.
        wave_tiles({slot_index, hi, lo, keep, saved, west});
        live_lo = lo;
        live_hi = hi;
        while (live_hi >= lo &&
               arena[index_of(2 * (base + live_hi - lo))] == free_code &&
               arena[index_of((2 * (base + live_hi - lo)) + 1)] == free_code) {
            charge(1);
            --live_hi;
        }
    }

  public:
    struct Input {
        std::string_view source;
        std::string_view support;
        int ticks;
        int size;
        std::uint64_t cap;
    };
    explicit Strip(Input input)
        : seed(input.source), support_table(input.support), last(input.ticks),
          count(input.size), limit(input.cap) {}
    Result run() {
        Result result;
        try {
            charge(kDiagonalLookupRows); // validation of the compiled local
                                         // relation
            for (int slot_index = 0;
                 (4 * slot_index) - kDiagonalByteCount <= last; ++slot_index) {
                wave(slot_index);
            }
            for (int column = 0; column < count; ++column) {
                if (((static_cast<unsigned>(
                          arena[index_of(arena_bytes - 1 - (column / 2))]) >>
                      bits_of(4 * (column % 2))) &
                     kDiagonalNibbleMask) > kDiagonalDecimalLast) {
                    throw Refused{};
                }
            }
            charge(static_cast<std::uint64_t>(count));
            // Live faces are dead now; the only surviving payload is the
            // immutable selected inlet. Both packed copies fit the bound.
            result.packed.reserve(index_of(output_bytes));
            for (int column = 0; column < output_bytes; ++column) {
                auto byte = arena[index_of(arena_bytes - 1 - column)];
                if (column == output_bytes - 1 && ((count % 2) != 0)) {
                    byte = static_cast<std::uint8_t>(
                        static_cast<unsigned>(byte) & kDiagonalNibbleMask);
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
    if (seed.size() != kDiagonalQuinary ||
        (seed != std::string_view("\x02\x04\x03\x07\x01", kDiagonalQuinary) &&
         seed != std::string_view("\x02\x04\x07\x08\x04", kDiagonalQuinary)) ||
        ticks < kDiagonalByteCount || ticks > kDiagonalCellLimit ||
        ((ticks % 2) != 0) || count < 1 || count > kDiagonalClockLimit ||
        count > kDiagonalQuinary + (ticks / 2) || cap > kDiagonalByteLimit ||
        support.size() != CARRY_SUPPORT.size() ||
        !std::equal(support.begin(), support.end(), CARRY_SUPPORT.begin(),
                    [](char first, std::uint8_t second) {
                        return static_cast<std::uint8_t>(first) == second;
                    })) {
        throw std::invalid_argument("invalid C0 diagonal source extent");
    }
    return Strip({seed, support, ticks, count, cap}).run();
}
} // namespace reflected_multiply::c0_diagonal
#endif
