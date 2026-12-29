#ifndef NUMBER_COMPILER_DENSE_DIGITPLANES_HPP
#define NUMBER_COMPILER_DENSE_DIGITPLANES_HPP

#include "../native_common/bitplane_word.hpp"
#include "relative_return.hpp"

#include <algorithm>
#include <array>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <optional>
#include <ratio>
#include <string>
#include <string_view>
#include <vector>

#if defined(__aarch64__) || defined(__arm64__)
#include <arm_neon.h>
#ifdef __APPLE__
#include <sys/sysctl.h>
#elif defined(__linux__)
#include <sys/auxv.h>
#ifndef HWCAP_PMULL
#include <asm/hwcap.h>
#endif
#endif
#endif

namespace reflected_multiply::dense {
constexpr int kDenseWordBits = 64;
constexpr int kDenseLastBit = 63;
constexpr int kDenseQuinary = 5;
constexpr int kDenseTrainMinimum = 512;
constexpr int kDenseDecimalRadix = 10;
constexpr int kDenseReadySentinel = 1000;
constexpr int kDenseTrainGuard = 14;
constexpr int kDenseResidueOffset = 15;
constexpr int kDensePeriodLimit = 12;
constexpr unsigned kDenseNibbleMask = 15U;

using Word = std::uint64_t;
using Planes = std::array<Word, kDenseQuinary>;

struct State {
    Planes r{}, c{}, s{}, t{};
};

// A carryless product with all ones gives inclusive prefix XOR. The target
// attribute isolates the instruction so a portable binary can check its
// availability before execution.
#if (defined(__aarch64__) || defined(__arm64__)) &&                            \
    (defined(__clang__) || defined(__GNUC__))
__attribute__((target("+crypto"))) inline Word pmull_prefix(Word value) {
    const auto product = vmull_p64(static_cast<poly64_t>(value),
                                   static_cast<poly64_t>(~Word{0}));
    return vgetq_lane_u64(vreinterpretq_u64_p128(product), 0);
}
inline bool has_pmull() {
    const char *portable = std::getenv("NUMBER_COMPILER_DENSE_PORTABLE");
    if (portable != nullptr && std::string_view(portable) == "1") {
        return false;
    }
#ifdef __APPLE__
    int available = 0;
    std::size_t size = sizeof(available);
    return sysctlbyname("hw.optional.arm.FEAT_PMULL", &available, &size,
                        nullptr, 0) == 0 &&
           available != 0;
#elif defined(__linux__) && defined(HWCAP_PMULL)
    return (getauxval(AT_HWCAP) & HWCAP_PMULL) != 0;
#else
    return false;
#endif
}
#else
inline bool has_pmull() { return false; }
#endif

inline Word prefix_parity(Word value, bool use_pmull) {
#if (defined(__aarch64__) || defined(__arm64__)) &&                            \
    (defined(__clang__) || defined(__GNUC__))
    if (use_pmull) {
        return pmull_prefix(value);
    }
#else
    (void)use_pmull;
#endif
    // Prefix within each nibble, then accumulate nibble parities with
    // one radix-16 multiplication. The first fifteen nibble sums are
    // at most 15; overflow of the sixteenth is outside the word.
    // No displacement-doubling scan on the portable 64-bit path.
    constexpr Word low = UINT64_C(0x1111111111111111);
    value ^= (value << 1U) & UINT64_C(0xeeeeeeeeeeeeeeee);
    value ^= (value << 2U) & UINT64_C(0xcccccccccccccccc);
    const Word totals = (value >> 3U) & low;
    const Word preceding = ((totals * low) & low) << 4U;
    return value ^ (preceding * kDenseNibbleMask);
}

// At each temporal position, y = b XOR (a AND inlet). The XOR prefix
// removes invert transitions, leaving a kill/generate/propagate carry scan.
struct CarryInput {
    Word selector;
    Word base_bits;
    int initial;
    bool use_pmull;
};
inline Word carry_scan(CarryInput input) {
    const auto &[selector, base_bits, initial, use_pmull] = input;
    const Word parity = prefix_parity(selector & base_bits, use_pmull) << 1U;
    const Word generate = (~selector) & (base_bits ^ parity);
    const Word propagate = selector | generate;
    return (propagate + generate + static_cast<Word>(initial)) ^ propagate ^
           generate ^ parity;
}

inline Planes quotient_five(Word bit, const Planes &value) {
    return {
        ~bit & (value[0] | value[1]),         ~bit & (value[2] | value[3]),
        (~bit & value[4]) | (bit & value[0]), bit & (value[1] | value[2]),
        bit & (value[3] | value[4]),
    };
}

inline Planes double_mod_five(const Planes &value, Word carry) {
    return {
        (value[0] & ~carry) | (value[2] & carry),
        (value[3] & ~carry) | (value[0] & carry),
        (value[1] & ~carry) | (value[3] & carry),
        (value[4] & ~carry) | (value[1] & carry),
        (value[2] & ~carry) | (value[4] & carry),
    };
}

struct DigitInput {
    State &state;
    int inlet;
    int count;
    bool emit;
    bool use_pmull;
};
template <int Multiplier> int digitplanes(DigitInput input) {
    auto &[state, inlet, count, emit, use_pmull] = input;
    const auto last_lane = static_cast<unsigned>(count - 1);
    if constexpr (Multiplier == 2) {
        const Word first_carry = state.c[1];
        const Word second_carry = state.t[1];
        const Word a0 = state.r[2] | state.r[4] | (state.r[1] & first_carry);
        const Word a1 = state.r[1] | state.r[4] | (state.r[3] & first_carry);
        const Word b0 = state.s[2] | state.s[4] | (state.s[1] & second_carry);
        const Word b1 = state.s[1] | state.s[4] | (state.s[3] & second_carry);
        const Word delta = b0 ^ b1;
        const Word beta = b0 ^ (a0 & delta);
        const Word mask =
            carry_scan({(a0 ^ a1) & delta, beta, inlet / 5, use_pmull});
        const Word q2 = a0 ^ ((a0 ^ a1) & mask);
        const Planes middle_planes = double_mod_five(state.s, q2);
        int result = static_cast<int>((second_carry >> last_lane) & 1U);
        for (int digit_index = 1; digit_index < kDenseQuinary; ++digit_index) {
            if (((middle_planes[static_cast<std::size_t>(digit_index)] >>
                  last_lane) &
                 1U) != 0) {
                result += 2 * digit_index;
            }
        }
        if (!emit) {
            return result;
        }
        Planes next_first = double_mod_five(middle_planes, second_carry);
        for (int digit_index = 0; digit_index < kDenseQuinary; ++digit_index) {
            auto &plane = next_first[static_cast<std::size_t>(digit_index)];
            plane = (plane << 1U) |
                    static_cast<Word>(inlet % kDenseQuinary == digit_index);
        }
        const Word cc = state.r[3] | state.r[4] | (state.r[2] & mask);
        const Word tt = state.s[3] | state.s[4] | (state.s[2] & q2);
        state.s = double_mod_five(double_mod_five(state.r, mask), first_carry);
        state.r = next_first;
        state.c[0] = ~cc;
        state.c[1] = cc;
        state.t[0] = ~tt;
        state.t[1] = tt;
        return result;
    } else {
        const Word d0 = state.c[1] ^ state.c[3];
        const Word d1 = state.t[1] ^ state.t[3];
        const Word z0 =
            state.c[2] ^ state.c[3] ^ (state.r[1] & d0) ^ state.s[1];
        const Word beta = (state.t[2] | state.t[3]) ^ (z0 & d1);
        const Word mask =
            carry_scan({d0 & d1, beta, (inlet / 2) % 2, use_pmull});
        const Word carry_digit = z0 ^ (mask & d0);
        int result =
            static_cast<int>((carry_digit >> last_lane) & 1U) * kDenseQuinary;
        for (int digit_index = 1; digit_index < kDenseQuinary; ++digit_index) {
            if (((state.t[static_cast<std::size_t>(digit_index)] >> last_lane) &
                 1U) != 0) {
                result += digit_index;
            }
        }
        if (!emit) {
            return result;
        }
        Planes high_planes = quotient_five(carry_digit, state.t);
        for (int digit_index = 0; digit_index < kDenseQuinary; ++digit_index) {
            auto &plane = high_planes[static_cast<std::size_t>(digit_index)];
            plane = (plane << 1U) | static_cast<Word>(inlet / 2 == digit_index);
        }
        const Word first_bit = state.r[1] ^ mask;
        const Planes second_carry =
            quotient_five(state.s[1], quotient_five(first_bit, state.c));
        const Planes first_carry = quotient_five(state.r[1], high_planes);
        const Word next_first =
            ((carry_digit ^ (state.t[1] | state.t[3])) << 1U) |
            static_cast<Word>(inlet % 2);
        const Word next_second = first_bit ^ (state.c[1] | state.c[3]);
        state.r[0] = ~next_first;
        state.r[1] = next_first;
        state.s[0] = ~next_second;
        state.s[1] = next_second;
        state.c = first_carry;
        state.t = second_carry;
        return result;
    }
}

template <int Multiplier>
constexpr int advance_uniform(std::array<int, 4> &state, int inlet) {
    constexpr int Base = 10 / Multiplier;
    int digit = inlet;
    for (std::size_t left = 0; left < state.size(); left += 2) {
        const auto right = left + 1;
        const int intermediate = (Multiplier * state[left]) + (digit / Base);
        const int result = (Multiplier * (intermediate % Base)) + state[right];
        state[left] = digit % Base;
        state[right] = intermediate / Base;
        digit = result;
    }
    return digit;
}

inline State uniform_planes(const std::array<int, 4> &state) {
    State value;
    value.r[static_cast<std::size_t>(state[0])] = ~Word{0};
    value.c[static_cast<std::size_t>(state[1])] = ~Word{0};
    value.s[static_cast<std::size_t>(state[2])] = ~Word{0};
    value.t[static_cast<std::size_t>(state[3])] = ~Word{0};
    return value;
}

inline void fill_unreached(State &target, const State &uniform, Word reached) {
    for (std::size_t index = 0; index < kDenseQuinary; ++index) {
        target.r[index] =
            (target.r[index] & reached) | (uniform.r[index] & ~reached);
        target.c[index] =
            (target.c[index] & reached) | (uniform.c[index] & ~reached);
        target.s[index] =
            (target.s[index] & reached) | (uniform.s[index] & ~reached);
        target.t[index] =
            (target.t[index] & reached) | (uniform.t[index] & ~reached);
    }
}

// The five supplied digits determine one cyclic joint-port grammar. Each
// four-tick layer moves by -4 modulo 5, so its temporal phase advances by
// one. A complete ordered transition checks both the digit and the port
// passed to the adjoining column.
template <int Multiplier> class PeriodicFront {
    static constexpr std::array<int, 5> motif =
        Multiplier == 2 ? std::array<int, 5>{6, 9, 2, 0, 7}
                        : std::array<int, 5>{9, 6, 7, 0, 2};

    static constexpr auto symbols = [] {
        std::array<std::array<int, 4>, kDenseQuinary> ports{};
        for (std::size_t phase = 0; phase < motif.size(); ++phase) {
            for (std::size_t offset = 1; offset < motif.size(); ++offset) {
                advance_uniform<Multiplier>(
                    ports[phase], motif[(phase + offset) % kDenseQuinary]);
            }
        }
        return ports;
    }();

    static_assert([] {
        for (std::size_t phase = 0; phase < motif.size(); ++phase) {
            auto outgoing = symbols[phase];
            const int emitted =
                advance_uniform<Multiplier>(outgoing, motif[phase]);
            const auto next = (phase + 1) % 5;
            if (emitted != motif[next] || outgoing != symbols[next]) {
                return false;
            }
        }
        return true;
    }());

    static constexpr auto windows = [] {
        std::array<State, kDenseQuinary> packed{};
        for (std::size_t phase = 0; phase < motif.size(); ++phase) {
            auto &word = packed[phase];
            for (std::size_t lane = 0; lane < kDenseWordBits; ++lane) {
                const auto &port = symbols[(phase + lane) % kDenseQuinary];
                const Word bit = Word{1} << lane;
                word.r[static_cast<std::size_t>(port[0])] |= bit;
                word.c[static_cast<std::size_t>(port[1])] |= bit;
                word.s[static_cast<std::size_t>(port[2])] |= bit;
                word.t[static_cast<std::size_t>(port[3])] |= bit;
            }
        }
        return packed;
    }();

    const std::size_t blocks_;

    static const State &window(std::size_t phase, std::size_t chunk) {
        return windows[(phase + (4 * (chunk % kDenseQuinary))) % kDenseQuinary];
    }

  public:
    explicit PeriodicFront(std::size_t blocks) : blocks_(blocks) {}
    static constexpr std::size_t table_bytes = sizeof(windows);

    bool matches_phase(const std::vector<State> &current,
                       std::size_t phase) const {
        if (current.size() != (blocks_ + kDenseLastBit) / kDenseWordBits) {
            return false;
        }
        for (std::size_t chunk = 0; chunk < current.size(); ++chunk) {
            const auto count =
                std::min<std::size_t>(64, blocks_ - (64 * chunk));
            const Word mask = bitplane_word::ones(static_cast<unsigned>(count));
            const auto &expected = window(phase, chunk);
            const auto &actual = current[chunk];
            for (std::size_t plane_index = 0; plane_index < kDenseQuinary;
                 ++plane_index) {
                if (((actual.r[plane_index] ^ expected.r[plane_index]) &
                     mask) != 0 ||
                    ((actual.c[plane_index] ^ expected.c[plane_index]) &
                     mask) != 0 ||
                    ((actual.s[plane_index] ^ expected.s[plane_index]) &
                     mask) != 0 ||
                    ((actual.t[plane_index] ^ expected.t[plane_index]) &
                     mask) != 0) {
                    return false;
                }
            }
        }
        return true;
    }

    static void restore(std::vector<State> &current, std::size_t phase) {
        for (std::size_t chunk = 0; chunk < current.size(); ++chunk) {
            current[chunk] = window(phase, chunk);
        }
    }

    static const State &phase_word(std::size_t phase, std::size_t chunk) {
        return window(phase, chunk);
    }

    static constexpr int gate4(int cell0, int cell1, int cell2, int cell3,
                               int cell4) {
        constexpr auto pair = [](int left, int digit, int right) {
            return relative_cell(Multiplier, kDenseDecimalRadix / Multiplier,
                                 left, digit, right);
        };
        return pair(pair(cell4, cell3, cell2), pair(cell3, cell2, cell1),
                    pair(cell2, cell1, cell0));
    }

    static constexpr int port(int digit) {
        if constexpr (Multiplier == 2) {
            return digit / kDenseQuinary;
        } else {
            return (digit / 2) % 2;
        }
    }

    static constexpr std::array<int, 5> train_base =
        Multiplier == 2 ? std::array<int, 5>{0, 0, 1, 0, 0}
                        : std::array<int, 5>{2, 0, 1, 0, 0};

    using ReadyRow = std::array<int, kDensePeriodLimit>;
    static constexpr std::array train_table{
        Multiplier == 2 ? ReadyRow{2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19}
                        : ReadyRow{1, 2, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16},
        ReadyRow{1, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 18},
        ReadyRow{1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 17},
        ReadyRow{2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 17, 18},
        ReadyRow{1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17},
    };

    static constexpr std::size_t train_table_bytes =
        sizeof(train_base) + sizeof(train_table);

    static constexpr std::size_t ready(std::size_t phase, std::size_t index) {
        const auto base = static_cast<std::size_t>(train_base[phase]);
        if (index < base) {
            return static_cast<std::size_t>(train_table[phase][index]);
        }
        const auto offset = index - base;
        return static_cast<std::size_t>(
                   train_table[phase][base + (offset % kDenseDecimalRadix)]) +
               (kDenseResidueOffset * (offset / kDenseDecimalRadix));
    }

    static constexpr int train_value(int column, int tick) {
        const int phase = ((column % 5) + 10 - ((4 * (tick % 5)) % 5)) % 5;
        return motif[static_cast<std::size_t>(phase)];
    }

    struct TrainInput {
        int phase;
        int column_offset;
        const std::array<int, 4> &state;
    };
    static constexpr std::optional<int> train_ready(TrainInput input) {
        const auto &[phase, column_offset, state] = input;
        const int earliest = std::max({state[0], state[1], state[2], state[3]});
        int best = kDenseReadySentinel;
        for (int tick = earliest; tick < earliest + kDenseQuinary; ++tick) {
            const int column = phase + column_offset;
            const int digit_minus4 = train_value(column - 4, tick);
            const int digit_minus3 = train_value(column - 3, tick);
            const int digit_minus2 = train_value(column - 2, tick);
            const int digit_minus1 = train_value(column - 1, tick);
            const int lo = gate4(digit_minus4, digit_minus3, digit_minus2,
                                 digit_minus1, 0);
            const int hi = gate4(digit_minus4, digit_minus3, digit_minus2,
                                 digit_minus1, Multiplier == 2 ? 5 : 2);
            for (int inlet = 0; inlet < kDenseDecimalRadix; ++inlet) {
                if (gate4(digit_minus4, digit_minus3, digit_minus2,
                          digit_minus1,
                          inlet) != (port(inlet) == 0 ? lo : hi)) {
                    return std::nullopt;
                }
            }
            if (lo == hi) {
                best = std::min(best, tick + 1);
            } else if (port(lo) == port(hi)) {
                best = std::min(best, tick + 2);
            }
        }
        return best;
    }
    static constexpr bool check_train() {
        for (int phase = 0; phase < kDenseQuinary; ++phase) {
            std::array<int, 4> state{};
            for (int column_offset = 0;
                 column_offset <
                 train_base[static_cast<std::size_t>(phase)] + kDenseTrainGuard;
                 ++column_offset) {
                const auto candidate =
                    train_ready({phase, column_offset, state});
                if (!candidate) {
                    return false;
                }
                const int best = *candidate;
                if (best != static_cast<int>(ready(
                                static_cast<std::size_t>(phase),
                                static_cast<std::size_t>(column_offset)))) {
                    return false;
                }
                state = {state[1], state[2], state[3], best};
            }
        }
        return true;
    }

    static_assert(check_train());

    static int phase_of(int digit) {
        for (std::size_t index = 0; index < motif.size(); ++index) {
            if (motif[index] == digit) {
                return static_cast<int>(index);
            }
        }
        return -1;
    }
    static int input(std::size_t phase) { return motif[phase % kDenseQuinary]; }
    int output(std::size_t phase) const {
        return motif[(phase + blocks_) % kDenseQuinary];
    }
};

struct WaveInput {
    const std::string &seed;
    std::size_t ticks;
    std::uint64_t &updates;
    std::uint64_t &front_columns;
    std::uint64_t &front_probes;
    std::uint64_t &train_columns;
    std::uint64_t &train_words_skipped;
    std::uint64_t &train_ready_lookups;
    std::uint64_t &front_table_bytes;
    double &setup_ms;
    bool enable_front;
};
template <int Multiplier> struct WaveContext {
    WaveInput input;
    std::size_t blocks;
    std::size_t width;
    std::vector<std::uint8_t> &output;
    std::array<int, 4> &uniform;
    std::vector<State> &states;
    bool use_pmull;
    std::optional<PeriodicFront<Multiplier>> &front;
    std::size_t &column;
    void run_train(std::size_t &phase, PeriodicFront<Multiplier> &train_front) {
        const auto &[seed, ticks, updates, front_columns, front_probes,
                     train_columns, train_words_skipped, train_ready_lookups,
                     front_table_bytes, setup_ms, enable_front] = input;
        front_table_bytes += PeriodicFront<Multiplier>::train_table_bytes;
        const auto origin = column;
        const auto origin_phase = phase;
        states.clear();
        while (column < width) {
            ++train_ready_lookups;
            const auto ready =
                PeriodicFront<Multiplier>::ready(origin_phase, column - origin);
            const auto cap = std::min(blocks, ready);
            while (states.size() < (cap + kDenseLastBit) / kDenseWordBits) {
                states.push_back(PeriodicFront<Multiplier>::phase_word(
                    phase, states.size()));
            }
            train_words_skipped += static_cast<std::uint64_t>(
                ((blocks + kDenseLastBit) / kDenseWordBits) - states.size());
            int digit =
                column < seed.size() ? seed[seed.size() - column - 1] - '0' : 0;
            for (std::size_t chunk = 0; chunk < states.size(); ++chunk) {
                const int count = static_cast<int>(
                    std::min<std::size_t>(64, cap - (64 * chunk)));
                digit = digitplanes<Multiplier>({
                    states[chunk],
                    digit,
                    count,
                    column + 1 < width,
                    use_pmull,
                });
                ++updates;
            }
            output[column] = static_cast<std::uint8_t>(
                blocks >= ready ? train_front.output(phase) : digit);
            if (blocks >= ready) {
                ++front_columns;
                ++train_columns;
            }
            ++column;
            phase = (phase + 1) % kDenseQuinary;
            if (blocks >= ready && cap % kDenseWordBits && column < width) {
                const Word mask =
                    bitplane_word::ones(static_cast<unsigned>(cap % 64));
                fill_unreached(states.back(),
                               PeriodicFront<Multiplier>::phase_word(
                                   phase, states.size() - 1),
                               mask);
            }
            if (cap == blocks) {
                break;
            }
        }
    }
    bool try_front() {
        const auto &[seed, ticks, updates, front_columns, front_probes,
                     train_columns, train_words_skipped, train_ready_lookups,
                     front_table_bytes, setup_ms, enable_front] = input;
        if (enable_front && column >= blocks &&
            column + kDenseWordBits <= seed.size() &&
            column % kDenseWordBits == 0) {
            const int first = seed[seed.size() - column - 1] - '0';
            const int start = PeriodicFront<Multiplier>::phase_of(first);
            bool patterned = start >= 0;
            for (std::size_t offset = 0; patterned && offset < kDenseWordBits;
                 ++offset) {
                const int digit =
                    seed[seed.size() - (column + offset) - 1] - '0';
                const int expected = PeriodicFront<Multiplier>::input(
                    static_cast<std::size_t>(start) + offset);
                patterned = digit == expected;
            }
            if (patterned) {
                ++front_probes;
                if (!front) {
                    const auto front_begin = std::chrono::steady_clock::now();
                    front.emplace(blocks);
                    front_table_bytes = PeriodicFront<Multiplier>::table_bytes;
                    setup_ms +=
                        std::chrono::duration<double, std::milli>(
                            std::chrono::steady_clock::now() - front_begin)
                            .count();
                }
                auto phase = static_cast<std::size_t>(start);
                if (front->matches_phase(states, phase)) {
                    do {
                        output[column] =
                            static_cast<std::uint8_t>(front->output(phase));
                        ++front_columns;
                        ++column;
                        phase = (phase + 1) % kDenseQuinary;
                    } while (column < seed.size() &&
                             seed[seed.size() - column - 1] - '0' ==
                                 PeriodicFront<Multiplier>::input(phase));
                    PeriodicFront<Multiplier>::restore(states, phase);
                    if (blocks >= kDenseTrainMinimum &&
                        seed.size() - column >= kDenseTrainMinimum) {
                        run_train(phase, *front);
                    }
                    return true;
                }
            }
        }
        return false;
    }
    void step() {
        const auto &[seed, ticks, updates, front_columns, front_probes,
                     train_columns, train_words_skipped, train_ready_lookups,
                     front_table_bytes, setup_ms, enable_front] = input;
        const std::size_t covered = std::min(blocks, column + 1);
        if (states.size() < (covered + kDenseLastBit) / kDenseWordBits) {
            states.push_back(uniform_planes(uniform));
        }
        int value =
            column < seed.size() ? seed[seed.size() - column - 1] - '0' : 0;
        for (std::size_t offset = 0; offset < states.size(); ++offset) {
            const auto count = static_cast<int>(
                std::min<std::size_t>(64, covered - (64 * offset)));
            value = digitplanes<Multiplier>(
                {states[offset], value, count, column + 1 < width, use_pmull});
            ++updates;
        }
        output[column] = static_cast<std::uint8_t>(value);
        if (blocks >= column + 1 && column + 1 < width) {
            advance_uniform<Multiplier>(uniform, value);
            if ((covered % kDenseWordBits) != 0) {
                const Word reached =
                    bitplane_word::ones(static_cast<unsigned>(covered % 64));
                fill_unreached(states.back(), uniform_planes(uniform), reached);
            }
        }
        ++column;
    }
};
template <int Multiplier>
std::vector<std::uint8_t> four_tick_wave_numeric(WaveInput input) {
    const auto &[seed, ticks, updates, front_columns, front_probes,
                 train_columns, train_words_skipped, train_ready_lookups,
                 front_table_bytes, setup_ms, enable_front] = input;
    const std::size_t blocks = ticks / 4;
    const std::size_t width = seed.size() + (4 * blocks);
    std::vector<std::uint8_t> output(width, 0);
    if (blocks == 0) {
        std::transform(
            seed.rbegin(), seed.rend(), output.begin(),
            [](char digit) { return static_cast<std::uint8_t>(digit - '0'); });
        return output;
    }

    // The physical zero halo is stationary. A source column can reach at
    // most one new four-tick layer. Every unreached layer sees a constant
    // inlet, whose exact four-gate response is carried in the uniform state.
    const auto setup_begin = std::chrono::steady_clock::now();
    std::array<int, 4> uniform{};
    std::vector<State> states;
    states.reserve((blocks + kDenseLastBit) / kDenseWordBits);
    const bool use_pmull = has_pmull();
    setup_ms += std::chrono::duration<double, std::milli>(
                    std::chrono::steady_clock::now() - setup_begin)
                    .count();
    std::optional<PeriodicFront<Multiplier>> front;
    std::size_t column = 0;
    WaveContext<Multiplier> context{
        input, blocks, width, output, uniform, states, use_pmull, front, column,
    };
    while (column < width) {
        if (!context.try_front()) {
            context.step();
        }
    }
    return output;
}

// Compatibility receiver for callers that consume the raw chart as text.
// Both interfaces execute the same packed wave exactly once.
template <int Multiplier>
std::string four_tick_wave(const std::string &seed, std::size_t ticks,
                           std::uint64_t &updates, std::uint64_t &front_columns,
                           std::uint64_t &front_probes,
                           std::uint64_t &train_columns,
                           std::uint64_t &train_words_skipped,
                           std::uint64_t &train_ready_lookups,
                           std::uint64_t &front_table_bytes, double &setup_ms,
                           bool enable_front) {
    const auto digits = four_tick_wave_numeric<Multiplier>({
        seed,
        ticks,
        updates,
        front_columns,
        front_probes,
        train_columns,
        train_words_skipped,
        train_ready_lookups,
        front_table_bytes,
        setup_ms,
        enable_front,
    });
    std::string text;
    text.reserve(digits.size());
    for (const auto digit : digits) {
        text.push_back(static_cast<char>('0' + digit));
    }
    return text;
}
} // namespace reflected_multiply::dense
#endif
