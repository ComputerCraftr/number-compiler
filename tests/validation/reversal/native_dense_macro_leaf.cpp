#include "dense_digitplanes.hpp"
#ifdef NUMBER_COMPILER_TEST_MACRO_REFUSAL
#include "dense_macro_action.hpp"
#include "rev10_periodic_memo.hpp"
#endif
#include "dense_macro_bank.hpp"
#include <algorithm>
#include <cassert>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <iostream>
#include <random>
#ifdef NUMBER_COMPILER_TEST_MACRO_REFUSAL
#include <stdexcept>
#endif
#include <string>

constexpr int decimal_radix = 10;
constexpr int period_length = 5;
constexpr int five_multiplier = 5;
constexpr int phase_count = 10;
constexpr int max_width = 16;
constexpr int trials_per_width = 80;
constexpr int bank_limit = 128;
constexpr int random_seed = 841;
#ifdef NUMBER_COMPILER_TEST_MACRO_REFUSAL
constexpr int fault_start = 64;
constexpr int prefill_count = 255;
constexpr int prefill_offset = 1000;
constexpr int probe_width = 32;
constexpr int collision_start = 33;
constexpr int hash_buckets = 512;
constexpr int memo_phase = 7;
constexpr int first_value = 11;
constexpr int second_value = 12;
constexpr int replacement_value = 13;
constexpr int repetition_count = 1024;
constexpr int memo_key_base = 10'000;
constexpr int temporary_value = 14;
constexpr int first_seed_length = 2400;
constexpr int full_seed_length = 5000;
#endif

namespace dense = reflected_multiply::dense;
namespace macro_detail = reflected_multiply::dense::macro_detail;
using dense::digitplanes;
using dense::MacroWork;
using dense::RawDigits;
using dense::uniform_planes;
#ifdef NUMBER_COMPILER_TEST_MACRO_REFUSAL
using dense::four_tick_wave;
using dense::macro_rectangle;
using dense::macro_rectangle_numeric;
using dense::macro_refuse_after_bands;
using dense::macro_test_invalid_width;
using dense::try_cartier_wave;
using dense::try_cartier_wave_numeric;
#endif

template <int M>
void periodic_word_controls(macro_detail::Bank<M> &bank, std::size_t width) {
    const auto matches_digit = [](std::uint8_t numeric, char literal) {
        return numeric == literal - '0';
    };
    macro_detail::BandRegion region{};
    region.pointed = "00190";
    for (std::size_t phase = 0; phase < phase_count; ++phase) {
        std::string periodic;
        for (std::size_t index = 0; index < width; ++index) {
            periodic += region.pointed[(phase + index) % period_length];
        }
        auto word = bank.periodic_word(region, width, phase);
        RawDigits read;
        bank.append_numeric(word, read);
        assert(std::ranges::equal(read, periodic, matches_digit));
        const auto old = width / 2;
        auto prefix = bank.source(periodic.substr(0, old));
        auto extended = bank.extend(prefix, width, region, phase + old);
        read.clear();
        bank.append_numeric(extended, read);
        assert(std::ranges::equal(read, periodic, matches_digit));
    }
}
struct WordTrial {
    std::size_t width;
    int trial;
};
template <int M> void word_control(std::mt19937 &rng, WordTrial input) {
    const auto [width, trial] = input;
    std::string source(width, '0');
    for (auto &digit : source) {
        digit = static_cast<char>('0' + (rng() % decimal_radix));
    }
    if (trial % 3 == 0) {
        source[0] = '0';
    }
    const int lanes = 1 + static_cast<int>(rng() % 64);
    auto state = uniform_planes({0, 0, 0, 0});
    const auto inlet = macro_detail::encode<M>(state, lanes);
    auto expected = source;
    for (auto &digit : expected) {
        digit = static_cast<char>(
            '0' + digitplanes<M>({state, digit - '0', lanes, true, false}));
    }
    MacroWork work;
    std::uint64_t updates = 0;
    macro_detail::Bank<M> bank(bank_limit, false, work, updates);
    auto root = bank.source(source);
    auto result = bank.apply(root, inlet, lanes);
    RawDigits actual;
    bank.append_numeric(result.output, actual);
    const auto matches_digit = [](std::uint8_t numeric, char literal) {
        return numeric == literal - '0';
    };
    assert(std::ranges::equal(actual, expected, matches_digit));
    assert(result.outlet == macro_detail::encode<M>(state, lanes));
    const auto previous = updates;
    assert(bank.apply(root, inlet, lanes).output == result.output);
    assert(updates == previous);
    periodic_word_controls(bank, width);
}
template <int M> void controls(unsigned seed) {
    std::mt19937 rng(seed + static_cast<unsigned>(M));
    for (std::size_t width = 1; width <= max_width; ++width) {
        for (int trial = 0; trial < trials_per_width; ++trial) {
            word_control<M>(rng, {width, trial});
        }
    }
}

#ifdef NUMBER_COMPILER_TEST_MACRO_REFUSAL
static std::string literal_step(std::string value, int multiplier) {
    std::reverse(value.begin(), value.end());
    int carry = 0;
    std::string result;
    for (auto it = value.rbegin(); it != value.rend(); ++it) {
        const int product = (multiplier * (*it - '0')) + carry;
        result.push_back(static_cast<char>('0' + (product % decimal_radix)));
        carry = product / decimal_radix;
    }
    while (carry != 0) {
        result.push_back(static_cast<char>('0' + (carry % decimal_radix)));
        carry /= decimal_radix;
    }
    while (result.size() > 1 && result.back() == '0') {
        result.pop_back();
    }
    std::reverse(result.begin(), result.end());
    return result;
}
template <int M>
void verify_physical(const std::string &seed, std::size_t ticks,
                     const std::string &output) {
    auto physical = seed;
    for (std::size_t index = 0; index < ticks; ++index) {
        physical = literal_step(physical, M);
    }
    auto materialized = output;
    std::reverse(materialized.begin(), materialized.end());
    const auto first = materialized.find_first_not_of('0');
    const auto last = materialized.find_last_not_of('0');
    materialized = first == std::string::npos
                       ? "0"
                       : materialized.substr(first, last - first + 1);
    if ((materialized.back() - '0') % M != 0) {
        materialized.push_back('0');
    }
    assert(materialized == physical);
}
template <int M> void continuation_case(const std::string &seed) {
    constexpr std::size_t blocks = 130;
    std::string source(seed.rbegin(), seed.rend());
    source.resize(seed.size() + (4 * blocks), '0');
    std::uint64_t baseline_updates = 0;
    std::uint64_t forced_updates = 0;
    MacroWork baseline;
    MacroWork forced;
    macro_refuse_after_bands.reset();
    const auto expected =
        macro_rectangle<M>(source, blocks, baseline_updates, baseline);
    assert(expected);
    macro_refuse_after_bands = fault_start;
    const auto actual =
        macro_rectangle<M>(source, blocks, forced_updates, forced);
    assert(actual && *actual == *expected);
    assert(forced.numeric_materializations == 1 &&
           forced.text_publications == 1);
    MacroWork numeric_work;
    std::uint64_t numeric_updates = 0;
    const auto numeric = macro_rectangle_numeric<M>(
        source, blocks, numeric_updates, numeric_work);
    assert(numeric && numeric->size() == expected->size());
    for (std::size_t index = 0; index < numeric->size(); ++index) {
        assert((*numeric)[index] ==
               static_cast<std::uint8_t>((*expected)[index] - '0'));
    }
    assert(numeric_work.numeric_materializations == 1 &&
           numeric_work.text_publications == 0);
    assert(numeric_work.continuation_bands == 2);
    assert(forced.continuation_bands == 2 && forced.bands == 3);
    assert(forced.refusals == 1);
    assert(forced_updates >= 2 * source.size());
    std::uint64_t literal_updates = 0;
    std::uint64_t front_columns = 0;
    std::uint64_t front_probes = 0;
    std::uint64_t train_columns = 0;
    std::uint64_t train_words = 0;
    std::uint64_t train_lookups = 0;
    std::uint64_t table_bytes = 0;
    double setup = 0;
    const auto literal = four_tick_wave<M>(
        seed, blocks * 4, literal_updates, front_columns, front_probes,
        train_columns, train_words, train_lookups, table_bytes, setup, false);
    assert(*actual == literal);
    verify_physical<M>(seed, 4 * blocks, *actual);
    macro_refuse_after_bands = 0;
    MacroWork early;
    std::uint64_t early_updates = 0;
    assert(!macro_rectangle<M>(source, blocks, early_updates, early));
    assert(!early.continuation_bands);
    macro_refuse_after_bands.reset();
    macro_test_invalid_width = true;
    bool invalid_width = false;
    try {
        MacroWork invalid;
        std::uint64_t invalid_updates = 0;
        (void)macro_rectangle<M>(source, blocks, invalid_updates, invalid);
    } catch (const std::logic_error &) {
        invalid_width = true;
    }
    macro_test_invalid_width = false;
    assert(invalid_width);
}
template <int M> void continuation_controls() {
    for (const std::string seed : {"123456789123", "5000012000003"}) {
        continuation_case<M>(seed);
    }
}
static void periodic_transaction_controls() {
    MacroWork work;
    std::uint64_t updates = 0;
    macro_detail::Bank<2> bank(bank_limit, false, work, updates);
    macro_detail::BandRegion region{};
    region.pointed = "7";
    for (std::size_t index = 0; index < prefill_count; ++index) {
        region.words.emplace(prefill_offset + index, 0, 1);
    }
    bool refused = false;
    try {
        bank.periodic_word(region, probe_width, 0);
    } catch (const macro_detail::Refused &) {
        refused = true;
    }
    assert(refused && region.words.size() == 255);
    assert(!region.words.find(16, 0) && !region.words.find(32, 0));
    for (std::size_t index = 0; index < prefill_count; ++index) {
        assert(*region.words.find(1000 + index, 0) == 1);
    }
    const auto hit = bank.periodic_word(region, 16, 0);
    assert(region.words.size() == 256);
    assert(bank.periodic_word(region, 16, 42) == hit);
    macro_detail::BandRegion interrupted{};
    interrupted.pointed = "7";
    std::size_t collision = collision_start;
    const auto bucket = [](std::size_t width) {
        return macro_detail::mix({macro_detail::mix({0, width}), 0}) %
               hash_buckets;
    };
    while (bucket(collision) != bucket(probe_width)) {
        ++collision;
    }
    interrupted.words.emplace(collision, 0, 1);
    macro_detail::cartier_fault = 3;
    macro_detail::cartier_fault_start = 0;
    macro_detail::cartier_completed = 0;
    refused = false;
    try {
        bank.periodic_word(interrupted, probe_width, 0);
    } catch (const macro_detail::Refused &) {
        refused = true;
    }
    assert(refused && interrupted.words.size() == 1);
    assert(*interrupted.words.find(collision, 0) == 1);
    macro_detail::cartier_fault = 0;
    macro_detail::cartier_fault_start = fault_start;
}

static void periodic_collision_controls() {
    macro_detail::RegionWordMemo memo;
    std::size_t first = 0;
    std::size_t second = 1;
    const auto bucket = [](std::size_t width) {
        return macro_detail::mix({macro_detail::mix({0, width}), memo_phase}) %
               hash_buckets;
    };
    while (bucket(first) != bucket(second)) {
        ++second;
    }
    memo.emplace(first, memo_phase, first_value);
    memo.emplace(second, memo_phase, second_value);
    memo.erase(first, memo_phase);
    assert(!memo.find(first, 7));
    assert(*memo.find(second, 7) == 12);
    memo.emplace(first, memo_phase, replacement_value);
    assert(*memo.find(first, 7) == 13 && *memo.find(second, 7) == 12);
    assert(!memo.find(first, 8));
    for (std::size_t index = 0; index < repetition_count; ++index) {
        memo.emplace(index + memo_key_base, 3, temporary_value);
        assert(*memo.find(index + 10'000, 3) == 14);
        memo.erase(index + memo_key_base, 3);
    }
    assert(memo.size() == 2 && *memo.find(first, 7) == 13 &&
           *memo.find(second, 7) == 12);
}

template <int M>
void cartier_fault_control(const std::string &seed, std::size_t ticks,
                           const std::string &baseline, int kind) {
    macro_detail::cartier_fault = kind;
    macro_detail::cartier_fault_start = fault_start;
    MacroWork work;
    std::uint64_t updates = 0;
    const auto actual = try_cartier_wave<M>(seed, ticks, updates, work);
    assert(actual && *actual == baseline);
    assert(work.numeric_materializations == 1 && work.text_publications == 1);
    MacroWork numeric_work;
    std::uint64_t numeric_updates = 0;
    const auto numeric =
        try_cartier_wave_numeric<M>(seed, ticks, numeric_updates, numeric_work);
    assert(numeric && numeric->size() == baseline.size());
    for (std::size_t index = 0; index < numeric->size(); ++index) {
        assert((*numeric)[index] ==
               static_cast<std::uint8_t>(baseline[index] - '0'));
    }
    assert(numeric_work.numeric_materializations == 1 &&
           numeric_work.text_publications == 0);
    assert(numeric_work.continuation_bands == 3);
    assert(work.refusals == 1 && work.continuation_bands == 3);
    assert(work.cartier_regions > 0 && work.cartier_digits > 0);
    assert(work.bands == 4 && updates >= 3 * actual->size());
}
template <int M> void cartier_continuation_controls() {
    std::string seed = "9";
    while (seed.size() < first_seed_length) {
        seed += '1';
    }
    seed += "807231";
    while (seed.size() < full_seed_length) {
        seed += '1';
    }
    seed += '3';
    constexpr std::size_t ticks = 1024;
    MacroWork expected_work;
    std::uint64_t expected_updates = 0;
    macro_detail::cartier_fault = 0;
    const auto expected =
        try_cartier_wave<M>(seed, ticks, expected_updates, expected_work);
    assert(expected && expected_work.cartier_regions > 0);
    macro_test_invalid_width = true;
    bool invalid_width = false;
    try {
        MacroWork invalid;
        std::uint64_t invalid_updates = 0;
        (void)try_cartier_wave<M>(seed, ticks, invalid_updates, invalid);
    } catch (const std::logic_error &) {
        invalid_width = true;
    }
    macro_test_invalid_width = false;
    assert(invalid_width);
    std::uint64_t baseline_updates = 0;
    std::uint64_t front_columns = 0;
    std::uint64_t front_probes = 0;
    std::uint64_t train_columns = 0;
    std::uint64_t train_words = 0;
    std::uint64_t train_lookups = 0;
    std::uint64_t table_bytes = 0;
    double setup = 0;
    const auto baseline = four_tick_wave<M>(
        seed, ticks, baseline_updates, front_columns, front_probes,
        train_columns, train_words, train_lookups, table_bytes, setup, false);
    assert(*expected == baseline);
    verify_physical<M>(seed, ticks, baseline);
    for (int kind : {1, 2, 3}) {
        cartier_fault_control<M>(seed, ticks, baseline, kind);
    }
    macro_detail::cartier_fault = 2;
    macro_detail::cartier_fault_start = 0;
    MacroWork early;
    std::uint64_t updates = 0;
    assert(!try_cartier_wave<M>(seed, ticks, updates, early));
    assert(!early.continuation_bands);
    macro_detail::cartier_fault = 2;
    macro_detail::cartier_fault_start = fault_start;
    MacroWork zero;
    updates = 0;
    const auto zero_result =
        try_cartier_wave<M>(std::string(5000, '0'), ticks, updates, zero);
    assert(zero_result && zero_result->size() == 5000 + ticks);
    assert(zero_result->find_first_not_of('0') == std::string::npos);
    assert(zero.refusals == 1 && zero.continuation_bands == 3);
    macro_detail::cartier_fault = 0;
    macro_detail::cartier_fault_start = fault_start;
}
#endif

int main() try {
    controls<2>(random_seed);
    controls<five_multiplier>(random_seed);
    MacroWork work;
    std::uint64_t updates = 0;
    macro_detail::Bank<2> bank(bank_limit, false, work, updates);
    const auto root = bank.source("00123456789012340012345678901234");
    const auto inlet = macro_detail::encode<2>(uniform_planes({0, 0, 0, 0}), 4);
    const auto response = bank.apply(root, inlet, 4);
    const auto joins = work.joins;
    const auto leaves = work.leaves;
    const auto before = updates;
    assert(bank.apply(root, inlet, 4).output == response.output);
    assert(work.hits && work.joins == joins && work.leaves == leaves &&
           updates == before);
#ifdef NUMBER_COMPILER_TEST_MACRO_REFUSAL
    periodic_collision_controls();
    periodic_transaction_controls();
    continuation_controls<2>();
    continuation_controls<five_multiplier>();
    cartier_continuation_controls<2>();
    cartier_continuation_controls<five_multiplier>();
#endif
} catch (const std::exception &error) {
    std::cerr << error.what() << '\n';
    return 1;
} catch (...) {
    std::cerr << "unexpected exception in dense macro controls\n";
    return 1;
}
