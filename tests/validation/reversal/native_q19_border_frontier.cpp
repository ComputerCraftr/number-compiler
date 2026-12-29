// Standalone exact audit: c++ -O2 -std=c++20 native_q19_border_frontier.cpp -o
// audit
#include "../../../src/number_compiler/kernels/native_reverse/q19_border_frontier.hpp"
#include "../../../src/number_compiler/kernels/native_reverse/q19_border_leaves.hpp"
#include <array>
#include <cassert>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <iostream>
#include <random>
#include <string>
#include <vector>

namespace {
using causal_add::border::apply;
using causal_add::border::Bank;
using causal_add::border::bilateral;
using causal_add::border::digit;
using causal_add::border::leaf;
using causal_add::border::Planes;
using causal_add::border::put;
using causal_add::border::receiving_slot;
using causal_add::border::Refused;
using causal_add::border::ResponseRow;
using causal_add::border::Work;
constexpr int kBudgetBytes = 65536;
constexpr int kBudgetTicks = 100;
constexpr int kMaxPairSum = 18;
constexpr int kBudgetWidth = 512;
constexpr int kRandomBankTicks = 40;
constexpr int kRadix = 10;
constexpr int kPairSymbols = 19;
constexpr int kRandomBankTrials = 8;
constexpr int kBankTicks = 12;
constexpr int kRandomLeafTrials = 200;
constexpr unsigned kMaxPairSumU = 18U;
constexpr int kUniformRunWidth = 16384;
constexpr unsigned kMiBShift = 20U;
constexpr std::uint64_t kCapMiB = 16ULL;
constexpr int kResponseSlots = 44;
constexpr int kLastDigit = 9;

using Digits = std::vector<unsigned>;
std::uint64_t marks = 0, endpoints = 0;
void check_leaf(const Digits &source, unsigned inlet_low, unsigned inlet_high,
                bool growth, unsigned prior) {
    Planes planes{};
    const unsigned width = unsigned(source.size());
    for (unsigned index = 0; index < width; ++index) {
        put(planes, index, source[index]);
    }
    const auto response =
        leaf(planes, width, inlet_low, inlet_high, growth, prior);
    Digits low(width);
    Digits high(width);
    Digits lin(width);
    Digits hin(width);
    Digits lout(width);
    Digits hout(width);
    unsigned carry = inlet_low;
    for (unsigned index = 0; index < width; ++index) {
        lin[index] = carry;
        low[index] = (source[index] + carry) % kRadix;
        carry = lout[index] = (source[index] + carry) / kRadix;
    }
    assert(apply(bilateral(planes, width).forward, inlet_low) == carry);
    carry = inlet_high;
    for (unsigned index = width; index-- > 0;) {
        hin[index] = carry;
        high[index] = (source[index] + carry) % kRadix;
        carry = hout[index] = (source[index] + carry) / kRadix;
    }
    assert(apply(bilateral(planes, width).backward, inlet_high) == carry);
    for (unsigned index = 0; index < width; ++index) {
        unsigned lo = 0;
        unsigned hi = 0;
        for (unsigned bit = 0; bit < 4; ++bit) {
            lo |= unsigned((response.mark.low[bit] >> index) & 1U) << bit;
            hi |= unsigned((response.mark.high[bit] >> index) & 1U) << bit;
        }
        assert(lo == low[index] && hi == high[index]);
        assert(((response.mark.incoming_low >> index) & 1U) == lin[index] &&
               ((response.mark.incoming_high >> index) & 1U) == hin[index]);
        assert(((response.mark.outgoing_low >> index) & 1U) == lout[index] &&
               ((response.mark.outgoing_high >> index) & 1U) == hout[index]);
        const auto previous_high = index == 0U ? prior : high[index - 1U];
        assert(digit(response.output, index) ==
               low[index] + (growth ? previous_high : high[index]));
        ++marks;
    }
}
void serial(Digits &source, int &center) {
    Digits full = source;
    if (center >= 0) {
        full.push_back(unsigned(2 * center));
    }
    full.insert(full.end(), source.rbegin(), source.rend());
    Digits digit_value;
    unsigned carry = 0;
    for (unsigned symbol : full) {
        digit_value.push_back((symbol + carry) % kRadix);
        carry = (symbol + carry) / kRadix;
    }
    if (carry != 0U) {
        digit_value.push_back(carry);
    }
    source.resize(digit_value.size() / 2);
    for (std::size_t index = 0; index < source.size(); ++index) {
        source[index] =
            digit_value[index] + digit_value[digit_value.size() - 1 - index];
    }
    center =
        digit_value.size() % 2 != 0U ? int(digit_value[source.size()]) : -1;
}
struct BankInput {
    Digits source;
    int center;
    unsigned ticks;
    std::uint64_t cap = kCapMiB << kMiBShift;
};
void check_bank(BankInput input) {
    auto &source = input.source;
    int &center = input.center;
    const auto ticks = input.ticks;
    const auto cap = input.cap;
    Work work;
    Bank bank(cap, work, center);
    assert(bank.admit([&](std::size_t index) { return source[index]; },
                      source.size(), false));
    for (unsigned index = 0; index < ticks; ++index) {
        try {
            try {
                bank.step();
            } catch (const Refused &) {
                bank.reclaim();
                bank.step();
            }
        } catch (const Refused &) {
            break;
        }
        serial(source, center);
        Digits got;
        bank.output([&](unsigned digit_value) { got.push_back(digit_value); });
        assert(got == source && bank.center == center);
        ++endpoints;
    }
    // Budget refusal cannot mutate the last committed root or center.
    Digits got;
    bank.output([&](unsigned digit_value) { got.push_back(digit_value); });
    assert(got == source && bank.center == center && work.peak_bytes <= cap);
}
// All 44 ports must remain distinct, regardless of insertion order. A
// reclaimed nonzero source must actually reuse a previously marked action.
struct ResponseInputs {
    ResponseRow &row;
    std::array<bool, kResponseSlots> &seen;
};
void check_response_slots(ResponseInputs input) {
    const auto &[row, seen] = input;
    for (unsigned inlet_low = 0; inlet_low < 2; ++inlet_low) {
        for (unsigned inlet_high = 0; inlet_high < 2; ++inlet_high) {
            auto index =
                receiving_slot(inlet_low, inlet_high, false, kLastDigit);
            assert(index < 44 && !seen[index]);
            seen[index] = true;
            for (unsigned digit_value = 0; digit_value < kRadix;
                 ++digit_value) {
                index =
                    receiving_slot(inlet_low, inlet_high, true, digit_value);
                assert(index < 44 && !seen[index]);
                seen[index] = true;
            }
        }
    }
    for (unsigned index = kResponseSlots; index-- > 0;) {
        assert(!row.get(index));
        row.set({index, index + 1});
    }
    for (unsigned index = 0; index < kResponseSlots; ++index) {
        assert(seen[index] && row.get(index) == index + 1);
    }
}
void check_response_bank() {
    ResponseRow row;
    std::array<bool, kResponseSlots> seen{};
    check_response_slots({row, seen});
    Work work;
    Bank bank(kCapMiB << kMiBShift, work, -1);
    Digits source(kUniformRunWidth, kMaxPairSum);
    int center = -1;
    bank.admit_period([](auto) { return kMaxPairSumU; }, {source.size(), 1});
    assert(work.nodes == 1); // One retained run represents all copies.
    std::uint64_t reused = 0;
    for (unsigned index = 0; index < kBankTicks; ++index) {
        bank.step();
        serial(source, center);
        const auto retained = work.retained_actions;
        bank.reclaim();
        const auto hits = work.hits;
        bank.step();
        serial(source, center);
        if (work.retained_actions > retained) {
            reused += work.hits - hits;
        }
        Digits got;
        bank.output([&](unsigned digit_value) { got.push_back(digit_value); });
        assert(got == source && bank.center == center);
    }
    assert(reused > 0);
    std::cout << "44 distinct response slots; retained-source hits=" << reused
              << "\n";
}
void audit_exhaustive() {
    for (unsigned width = 1; width <= 4; ++width) {
        unsigned count = 1;
        for (unsigned index = 0; index < width; ++index) {
            count *= kPairSymbols;
        }
        for (unsigned rank = 0; rank < count; ++rank) {
            Digits source(width);
            unsigned letters = rank;
            for (auto &symbol : source) {
                symbol = letters % kPairSymbols;
                letters /= kPairSymbols;
            }
            for (unsigned inlet_low = 0; inlet_low < 2; ++inlet_low) {
                for (unsigned inlet_high = 0; inlet_high < 2; ++inlet_high) {
                    check_leaf(source, inlet_low, inlet_high, false, 0);
                    check_leaf(source, inlet_low, inlet_high, true,
                               (rank + inlet_low + inlet_high) % kRadix);
                }
            }
        }
    }
}
void audit_random_leaves(std::mt19937 &rng) {
    for (unsigned width : {31U, 32U, 33U, 63U, 64U}) {
        for (unsigned trial = 0; trial < kRandomLeafTrials; ++trial) {
            Digits source(width);
            for (auto &symbol : source) {
                symbol = static_cast<unsigned>(rng() % kPairSymbols);
            }
            for (unsigned inlet_low = 0; inlet_low < 2; ++inlet_low) {
                for (unsigned inlet_high = 0; inlet_high < 2; ++inlet_high) {
                    check_leaf(source, inlet_low, inlet_high, false, 0);
                    check_leaf(source, inlet_low, inlet_high, true,
                               static_cast<unsigned>(rng() % kRadix));
                }
            }
        }
    }
}
void audit_banks(std::mt19937 &rng) {
    for (unsigned width : {
             1U,
             31U,
             63U,
             64U,
             65U,
             127U,
             128U,
             129U,
             191U,
             192U,
             193U,
             255U,
             256U,
             257U,
         }) {
        for (unsigned value = 1; value < kPairSymbols; ++value) {
            for (int center : {-1, 0, 5, 9}) {
                check_bank({Digits(width, value), center, kBankTicks});
            }
        }
        for (unsigned trial = 0; trial < kRandomBankTrials; ++trial) {
            Digits source(width);
            for (auto &symbol : source) {
                symbol = static_cast<unsigned>(rng() % kPairSymbols);
            }
            source[0] = 1U + static_cast<unsigned>(rng() % kMaxPairSum);
            check_bank({
                source,
                trial % 2 != 0U ? int(rng() % kRadix) : -1,
                kRandomBankTicks,
            });
        }
    }
}
void audit(unsigned seed) {
    check_response_bank();
    std::mt19937 rng(seed);
    audit_exhaustive();
    audit_random_leaves(rng);
    audit_banks(rng);
    check_bank(
        {Digits(kBudgetWidth, kMaxPairSum), -1, kBudgetTicks, kBudgetBytes});
    std::cout << "joint marked columns=" << marks
              << " recursive endpoints=" << endpoints << "\n";
}
} // namespace

int main(int argc, char **argv) try {
    const auto seed = argc == 2 ? unsigned(std::stoul(argv[1])) : 9917U;
    audit(seed);
    return 0;
} catch (const std::exception &error) {
    std::cerr << error.what() << "\n";
    return 1;
}
