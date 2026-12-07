#include "dense_macro_action.hpp"
#include <cassert>
#include <random>

using namespace rev10::dense;

template <int M> void controls() {
    std::mt19937 rng(841 + M);
    for (std::size_t width = 1; width <= 16; ++width) {
        for (int trial = 0; trial < 80; ++trial) {
            std::string source(width, '0');
            for (auto &digit : source)
                digit = static_cast<char>('0' + rng() % 10);
            if (trial % 3 == 0)
                source[0] = '0';
            const int lanes = 1 + static_cast<int>(rng() % 64);
            auto state = uniform_planes({0, 0, 0, 0});
            const auto inlet = macro_detail::encode<M>(state, lanes);
            auto expected = source;
            for (auto &digit : expected)
                digit =
                    static_cast<char>('0' + digitplanes<M>(state, digit - '0',
                                                           lanes, true, false));
            MacroWork work;
            std::uint64_t updates = 0;
            macro_detail::Bank<M> bank(128, false, work, updates);
            auto root = bank.source(source);
            auto result = bank.apply(root, inlet, lanes);
            std::string actual;
            bank.append(result.output, actual);
            assert(actual == expected);
            assert(result.outlet == macro_detail::encode<M>(state, lanes));
            const auto previous = updates;
            assert(bank.apply(root, inlet, lanes).output == result.output);
            assert(updates == previous);
            macro_detail::BandRegion region{0,       0,       0,  0, 0,
                                            nullptr, "00190", {}, {}};
            for (std::size_t phase = 0; phase < 10; ++phase) {
                std::string periodic;
                for (std::size_t i = 0; i < width; ++i)
                    periodic += region.pointed[(phase + i) % 5];
                auto word = bank.periodic_word(region, width, phase);
                std::string read;
                bank.append(word, read);
                assert(read == periodic);
                const auto old = width / 2;
                auto prefix = bank.source(periodic.substr(0, old));
                auto extended = bank.extend(prefix, width, region, phase + old);
                read.clear();
                bank.append(extended, read);
                assert(read == periodic);
            }
        }
    }
}

#ifdef NUMBER_COMPILER_TEST_MACRO_REFUSAL
std::string literal_step(std::string value, int multiplier) {
    std::reverse(value.begin(), value.end());
    int carry = 0;
    std::string result;
    for (auto it = value.rbegin(); it != value.rend(); ++it) {
        const int p = multiplier * (*it - '0') + carry;
        result.push_back(static_cast<char>('0' + p % 10));
        carry = p / 10;
    }
    while (carry) {
        result.push_back(static_cast<char>('0' + carry % 10));
        carry /= 10;
    }
    while (result.size() > 1 && result.back() == '0')
        result.pop_back();
    std::reverse(result.begin(), result.end());
    return result;
}
template <int M> void continuation_controls() {
    for (const std::string seed : {"123456789123", "5000012000003"}) {
        constexpr std::size_t blocks = 130;
        std::string source(seed.rbegin(), seed.rend());
        source.resize(seed.size() + 4 * blocks, '0');
        std::uint64_t baseline_updates = 0, forced_updates = 0;
        MacroWork baseline, forced;
        macro_refuse_after_bands.reset();
        const auto expected =
            macro_rectangle<M>(source, blocks, baseline_updates, baseline);
        assert(expected);
        macro_refuse_after_bands = 64;
        const auto actual =
            macro_rectangle<M>(source, blocks, forced_updates, forced);
        assert(actual && *actual == *expected);
        assert(forced.continuation_bands == 2 && forced.bands == 3);
        assert(forced.refusals == 1);
        assert(forced_updates >= 2 * source.size());
        std::uint64_t literal_updates = 0, a = 0, b = 0, c = 0, d = 0, e = 0,
                      f = 0;
        double setup = 0;
        const auto literal = four_tick_wave<M>(
            seed, blocks * 4, literal_updates, a, b, c, d, e, f, setup, false);
        assert(*actual == literal);
        auto physical = seed;
        for (std::size_t i = 0; i < 4 * blocks; ++i)
            physical = literal_step(physical, M);
        auto materialized = *actual;
        std::reverse(materialized.begin(), materialized.end());
        const auto first = materialized.find_first_not_of('0');
        const auto last = materialized.find_last_not_of('0');
        materialized = first == std::string::npos
                           ? "0"
                           : materialized.substr(first, last - first + 1);
        if ((materialized.back() - '0') % M != 0)
            materialized.push_back('0');
        assert(materialized == physical);
        macro_refuse_after_bands = 0;
        MacroWork early;
        std::uint64_t early_updates = 0;
        assert(!macro_rectangle<M>(source, blocks, early_updates, early));
        assert(!early.continuation_bands);
        macro_refuse_after_bands.reset();
    }
}
#endif

int main() {
    controls<2>();
    controls<5>();
    MacroWork work;
    std::uint64_t updates = 0;
    macro_detail::Bank<2> bank(128, false, work, updates);
    const auto root = bank.source("00123456789012340012345678901234");
    const auto inlet = macro_detail::encode<2>(uniform_planes({0, 0, 0, 0}), 4);
    const auto response = bank.apply(root, inlet, 4);
    const auto joins = work.joins, leaves = work.leaves, before = updates;
    assert(bank.apply(root, inlet, 4).output == response.output);
    assert(work.hits && work.joins == joins && work.leaves == leaves &&
           updates == before);
#ifdef NUMBER_COMPILER_TEST_MACRO_REFUSAL
    continuation_controls<2>();
    continuation_controls<5>();
#endif
}
