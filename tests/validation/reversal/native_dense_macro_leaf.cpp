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

int main() {
    controls<2>();
    controls<5>();
}
