#include "dense_digitplanes.hpp"
#include "dense_macro_action.hpp"
#include "dense_macro_bank.hpp"
#include <algorithm>
#include <cassert>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <iostream>
#include <limits>
#include <string>

constexpr int radix = 10;
constexpr int reference_ticks = 1024;
constexpr int repetitions = 512;

namespace dense = reflected_multiply::dense;

static std::string literal_step(std::string value, int multiplier) {
    std::reverse(value.begin(), value.end());
    int carry = 0;
    std::string result;
    for (auto it = value.rbegin(); it != value.rend(); ++it) {
        const int product = (multiplier * (*it - '0')) + carry;
        result.push_back(static_cast<char>('0' + (product % radix)));
        carry = product / radix;
    }
    while (carry != 0) {
        result.push_back(static_cast<char>('0' + (carry % radix)));
        carry /= radix;
    }
    while (result.size() > 1 && result.back() == '0') {
        result.pop_back();
    }
    std::reverse(result.begin(), result.end());
    return result;
}

template <int M> void controls(const std::string &seed) {
    constexpr std::size_t ticks = 1027;
    dense::MacroWork work;
    std::uint64_t updates = 0;
    const auto numeric =
        dense::try_cartier_wave_numeric<M>(seed, ticks, updates, work);
    assert(numeric && work.numeric_materializations == 1 &&
           work.text_publications == 0);
    std::string rendered;
    rendered.reserve(numeric->size());
    for (const auto digit : *numeric) {
        rendered += static_cast<char>('0' + digit);
    }
    const auto *output = &rendered;
    assert(work.cartier_regions == 2 && work.refusals == 1);
    assert(work.committed_blocks == 64 && work.resumed_blocks == 192);
    assert(work.bands == 4 && dense::completed_raw_blocks(work, ticks));
    auto wrong = work;
    ++wrong.committed_blocks;
    assert(!dense::completed_raw_blocks(wrong, ticks));
    wrong.committed_blocks = std::numeric_limits<std::uint64_t>::max();
    assert(!dense::completed_raw_blocks(wrong, ticks));
    std::uint64_t baseline_updates = 0;
    std::uint64_t front_columns = 0;
    std::uint64_t front_probes = 0;
    std::uint64_t train_columns = 0;
    std::uint64_t train_words = 0;
    std::uint64_t train_lookups = 0;
    std::uint64_t table_bytes = 0;
    double setup = 0;
    assert(*output == dense::four_tick_wave<M>(seed, reference_ticks,
                                               baseline_updates, front_columns,
                                               front_probes, train_columns,
                                               train_words, train_lookups,
                                               table_bytes, setup, false));
    auto physical = seed;
    for (int index = 0; index < reference_ticks; ++index) {
        physical = literal_step(physical, M);
    }
    auto word = *output;
    std::reverse(word.begin(), word.end());
    const auto first = word.find_first_not_of('0');
    const auto last = word.find_last_not_of('0');
    word =
        first == std::string::npos ? "0" : word.substr(first, last - first + 1);
    if ((word.back() - '0') % M != 0) {
        word.push_back('0');
    }
    assert(word == physical);
}

int main() try {
    std::string seed;
    for (int index = 0; index < repetitions; ++index) {
        seed += "4158";
    }
    seed += '7';
    for (int index = 0; index < repetitions; ++index) {
        seed += "5148";
    }
    controls<2>(seed);
    controls<radix / 2>(seed);
} catch (const std::exception &error) {
    std::cerr << error.what() << '\n';
    return 1;
} catch (...) {
    std::cerr << "unexpected exception in Cartier capacity controls\n";
    return 1;
}
