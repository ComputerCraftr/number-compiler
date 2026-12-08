#include "dense_macro_action.hpp"
#include "rev10.hpp"

#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>

namespace rev10 {
extern bool dispatch_test_bad_coverage;
extern std::uint64_t dispatch_test_committed, dispatch_test_resumed;
extern std::uint64_t dispatch_test_text_decodes, dispatch_test_fringe_buffers,
    dispatch_test_final_encodes, dispatch_test_packed_fallbacks;
std::array<int, 4> events{};
void dispatch_test_event(int event);
void dispatch_test_event(int event) {
    ++events[static_cast<std::size_t>(event)];
}
} // namespace rev10

static std::string literal(std::string value, int multiplier, int ticks) {
    while (ticks-- > 0) {
        std::string out;
        int carry = 0;
        for (const char digit : value) {
            const int product = (multiplier * (digit - '0')) + carry;
            out += static_cast<char>('0' + (product % 10));
            carry = product / 10;
        }
        while (carry != 0) {
            out += static_cast<char>('0' + (carry % 10));
            carry /= 10;
        }
        std::reverse(out.begin(), out.end());
        const auto first = out.find_first_not_of('0');
        value = first == std::string::npos ? "0" : out.substr(first);
    }
    return value;
}

template <int Multiplier> static void check_wave_receivers() {
    for (std::size_t ticks : std::array<std::size_t, 4>{0, 1, 128, 131}) {
        std::uint64_t u = 0, a = 0, b = 0, c = 0, d = 0, e = 0, f = 0;
        double setup = 0;
        const auto numeric = rev10::dense::four_tick_wave_numeric<Multiplier>(
            "1001", ticks, u, a, b, c, d, e, f, setup, false);
        const std::array<std::uint64_t, 7> counts{u, a, b, c, d, e, f};
        u = a = b = c = d = e = f = 0;
        const auto text = rev10::dense::four_tick_wave<Multiplier>(
            "1001", ticks, u, a, b, c, d, e, f, setup, false);
        if (counts != std::array<std::uint64_t, 7>{u, a, b, c, d, e, f} ||
            text.size() != numeric.size()) {
            throw std::runtime_error("packed wave receiver changed work");
        }
        for (std::size_t i = 0; i < numeric.size(); ++i) {
            if (text[i] != static_cast<char>('0' + numeric[i])) {
                throw std::runtime_error("packed wave receivers differ");
            }
        }
    }
}

int main() {
    check_wave_receivers<2>();
    check_wave_receivers<5>();
    setenv("NUMBER_COMPILER_ENABLE_REV10_DENSE", "1", 1);
    setenv("NUMBER_COMPILER_REV10_MACRO", "1", 1);
    setenv("NUMBER_COMPILER_REV10_CARTIER", "1", 1);
    unsetenv("NUMBER_COMPILER_ENABLE_REV10_FRONT");
    // Long enough to try Cartier, but the periodic graph does not close.
    std::string source;
    for (int i = 0; i < 512; ++i) {
        source += "1234567890";
    }
    source += '1';
    for (int multiplier : {2, 5}) {
        rev10::events = {};
        const auto attempted =
            rev10::nth(source, multiplier, 1024, "diagonal", 3);
        if (rev10::events[1] != 1 || rev10::events[2] != 1 ||
            rev10::events[3] != 1) {
            throw std::runtime_error(
                "shared admission or fallback was not exercised");
        }
        setenv("NUMBER_COMPILER_REV10_MACRO", "0", 1);
        const auto packed = rev10::nth(source, multiplier, 1024, "diagonal", 3);
        if (attempted.digits != packed.digits) {
            throw std::runtime_error(
                "dispatch fallback changed the physical result");
        }
        setenv("NUMBER_COMPILER_REV10_MACRO", "1", 1);
    }
    // This is deliberately a test-injected failure, not evidence that the
    // production capacity is reached by this source. It interrupts after a
    // committed 256-tick band and checks the physical successor and trim.
    setenv("NUMBER_COMPILER_REV10_CARTIER", "0", 1);
    for (int multiplier : {2, 5}) {
        for (int remainder = 0; remainder < 4; ++remainder) {
            const int ticks = 1024 + remainder;
            for (std::size_t completed :
                 std::array<std::size_t, 4>{0, 64, 128, 192}) {
                rev10::dense::macro_refuse_after_bands = completed;
                const auto resumed =
                    rev10::nth("1001", multiplier, ticks, "diagonal", 3);
                rev10::dense::macro_refuse_after_bands.reset();
                if (resumed.digits != literal("1001", multiplier, ticks) ||
                    resumed.stats.macro_refusals != 1 ||
                    resumed.stats.tiles != 0 ||
                    (completed > 0 && resumed.stats.macro_bands != 4) ||
                    (completed > 0 &&
                     rev10::dispatch_test_committed != completed) ||
                    (completed > 0 &&
                     rev10::dispatch_test_resumed != 256 - completed) ||
                    rev10::dispatch_test_text_decodes != 0 ||
                    rev10::dispatch_test_packed_fallbacks !=
                        (completed == 0 ? 1U : 0U) ||
                    rev10::dispatch_test_fringe_buffers !=
                        (remainder == 0 ? 0 : 1) ||
                    rev10::dispatch_test_final_encodes != 1 ||
                    resumed.stats.fringe_gates !=
                        static_cast<std::uint64_t>((4 + ticks) * remainder)) {
                    throw std::runtime_error(
                        "numeric fringe continuation failed");
                }
            }
        }
    }
    setenv("NUMBER_COMPILER_REV10_CARTIER", "1", 1);
    std::string cartier_seed = "9";
    while (cartier_seed.size() < 2400) {
        cartier_seed += '1';
    }
    cartier_seed += "807231";
    while (cartier_seed.size() < 5000) {
        cartier_seed += '1';
    }
    cartier_seed += '3';
    for (int multiplier : {2, 5}) {
        const auto expected = literal(cartier_seed, multiplier, 1024);
        for (int fault : {1, 2, 3}) {
            rev10::dense::macro_detail::cartier_fault = fault;
            rev10::dense::macro_detail::cartier_fault_start = 64;
            const auto resumed =
                rev10::nth(cartier_seed, multiplier, 1024, "diagonal", 3);
            rev10::dense::macro_detail::cartier_fault = 0;
            if (resumed.digits != expected ||
                resumed.stats.macro_refusals != 1 ||
                resumed.stats.macro_bands != 4 ||
                resumed.stats.cartier_regions == 0 ||
                resumed.stats.tiles != 0) {
                throw std::runtime_error("forced Cartier continuation failed");
            }
        }
    }
    setenv("NUMBER_COMPILER_REV10_CARTIER", "0", 1);
    rev10::dispatch_test_bad_coverage = true;
    bool rejected = false;
    try {
        (void)rev10::nth("73", 2, 1027, "diagonal", 3);
    } catch (const std::runtime_error &error) {
        rejected =
            std::string(error.what()) == "incomplete native macro coverage";
    }
    rev10::dispatch_test_bad_coverage = false;
    if (!rejected) {
        throw std::runtime_error("wrong complete-action coverage was accepted");
    }
    std::cout << "one source probe and exact packed fallback\n";
}
