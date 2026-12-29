#include "dense_macro_action.hpp"
#include "dense_macro_bank.hpp"
#include "reflected_multiply_engine.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <iostream>
#include <stdexcept>
#include <stdlib.h>
#include <string>

namespace {
constexpr int kDecimalRadix = 10;
constexpr int kFiveMultiplier = 5;
constexpr std::size_t kMetricCount = 7;
constexpr int kSourceCopies = 512;
constexpr std::size_t kPhysicalBand = 256;
constexpr std::size_t kFirstCartierLength = 2400;
constexpr std::size_t kSecondCartierLength = 5000;
constexpr int kCartierFaultStart = 64;
constexpr int kBadCoverageTicks = 1027;
struct LiteralRequest {
    int multiplier;
    int ticks;
};
} // namespace

namespace reflected_multiply {
extern bool dispatch_test_bad_coverage;
extern std::uint64_t dispatch_test_committed, dispatch_test_resumed;
extern std::uint64_t dispatch_test_text_decodes, dispatch_test_fringe_buffers,
    dispatch_test_final_encodes, dispatch_test_packed_fallbacks,
    dispatch_test_source_preparations;
std::array<int, 4> events{};
void dispatch_test_event(int event);
void dispatch_test_event(int event) {
    ++events[static_cast<std::size_t>(event)];
}
} // namespace reflected_multiply

static std::string literal(std::string value, LiteralRequest request) {
    auto [multiplier, ticks] = request;
    while (ticks-- > 0) {
        std::string out;
        int carry = 0;
        for (const char digit : value) {
            const int product = (multiplier * (digit - '0')) + carry;
            out += static_cast<char>('0' + (product % kDecimalRadix));
            carry = product / kDecimalRadix;
        }
        while (carry != 0) {
            out += static_cast<char>('0' + (carry % kDecimalRadix));
            carry /= kDecimalRadix;
        }
        std::reverse(out.begin(), out.end());
        const auto first = out.find_first_not_of('0');
        value = first == std::string::npos ? "0" : out.substr(first);
    }
    return value;
}

template <int Multiplier> static void check_wave_receivers() {
    for (std::size_t ticks : std::array<std::size_t, 4>{0, 1, 128, 131}) {
        std::uint64_t updates = 0;
        std::uint64_t front_columns = 0;
        std::uint64_t front_probes = 0;
        std::uint64_t train_columns = 0;
        std::uint64_t train_words_skipped = 0;
        std::uint64_t train_ready_lookups = 0;
        std::uint64_t front_table_bytes = 0;
        double setup = 0;
        const auto numeric =
            reflected_multiply::dense::four_tick_wave_numeric<Multiplier>({
                "1001",
                ticks,
                updates,
                front_columns,
                front_probes,
                train_columns,
                train_words_skipped,
                train_ready_lookups,
                front_table_bytes,
                setup,
                false,
            });
        const std::array<std::uint64_t, kMetricCount> counts{
            updates,           front_columns,       front_probes,
            train_columns,     train_words_skipped, train_ready_lookups,
            front_table_bytes,
        };
        updates = front_columns = front_probes = train_columns = 0;
        train_words_skipped = train_ready_lookups = front_table_bytes = 0;
        const auto text = reflected_multiply::dense::four_tick_wave<Multiplier>(
            "1001", ticks, updates, front_columns, front_probes, train_columns,
            train_words_skipped, train_ready_lookups, front_table_bytes, setup,
            false);
        if (counts !=
                std::array<std::uint64_t, kMetricCount>{
                    updates,
                    front_columns,
                    front_probes,
                    train_columns,
                    train_words_skipped,
                    train_ready_lookups,
                    front_table_bytes,
                } ||
            text.size() != numeric.size()) {
            throw std::runtime_error("packed wave receiver changed work");
        }
        for (std::size_t index = 0; index < numeric.size(); ++index) {
            if (text[index] != static_cast<char>('0' + numeric[index])) {
                throw std::runtime_error("packed wave receivers differ");
            }
        }
    }
}

static void check_dispatch_fallback() {
    // Long enough to try Cartier, but the periodic graph does not close.
    std::string source;
    for (int copy = 0; copy < kSourceCopies; ++copy) {
        source += "1234567890";
    }
    source += '1';
    for (int multiplier : {2, kFiveMultiplier}) {
        reflected_multiply::events = {};
        const auto attempted =
            reflected_multiply::nth(source, multiplier, 1024, "diagonal", 3);
        if (reflected_multiply::events[1] != 1 ||
            reflected_multiply::events[2] != 1 ||
            reflected_multiply::events[3] != 1 ||
            reflected_multiply::dispatch_test_source_preparations != 1) {
            throw std::runtime_error(
                "shared admission or fallback was not exercised");
        }
        setenv("NUMBER_COMPILER_REV10_MACRO", "0", 1);
        const auto packed =
            reflected_multiply::nth(source, multiplier, 1024, "diagonal", 3);
        if (attempted.digits != packed.digits) {
            throw std::runtime_error(
                "dispatch fallback changed the physical result");
        }
        setenv("NUMBER_COMPILER_REV10_MACRO", "1", 1);
    }
}
static void check_source_binding() {
    {
        std::string first = "1001";
        std::string second = "1001";
        reflected_multiply::dense::ReflectedSource reflected(first);
        reflected_multiply::dense::MacroWork work;
        (void)reflected.prepare(first, work);
        bool rejected = false;
        try {
            (void)reflected.prepare(second, work);
        } catch (const std::invalid_argument &) {
            rejected = true;
        }
        if (!rejected || work.source_preparations != 1) {
            throw std::runtime_error(
                "reflected source binding was not enforced");
        }
    }
}
static void check_numeric_continuation() {
    // This is deliberately a test-injected failure, not evidence that the
    // production capacity is reached by this source. It interrupts after a
    // committed 256-tick band and checks the physical successor and trim.
    setenv("NUMBER_COMPILER_REV10_CARTIER", "0", 1);
    for (int multiplier : {2, kFiveMultiplier}) {
        for (int remainder = 0; remainder < 4; ++remainder) {
            const int ticks = 1024 + remainder;
            for (std::size_t completed :
                 std::array<std::size_t, 4>{0, 64, 128, 192}) {
                reflected_multiply::dense::macro_refuse_after_bands = completed;
                const auto resumed = reflected_multiply::nth(
                    "1001", multiplier, ticks, "diagonal", 3);
                reflected_multiply::dense::macro_refuse_after_bands.reset();
                if (resumed.digits != literal("1001", {multiplier, ticks}) ||
                    resumed.stats.macro_refusals != 1 ||
                    resumed.stats.tiles != 0 ||
                    (completed > 0 && resumed.stats.macro_bands != 4) ||
                    (completed > 0 &&
                     reflected_multiply::dispatch_test_committed !=
                         completed) ||
                    (completed > 0 &&
                     reflected_multiply::dispatch_test_resumed !=
                         kPhysicalBand - completed) ||
                    reflected_multiply::dispatch_test_text_decodes != 0 ||
                    reflected_multiply::dispatch_test_packed_fallbacks !=
                        (completed == 0 ? 1U : 0U) ||
                    reflected_multiply::dispatch_test_fringe_buffers !=
                        (remainder == 0 ? 0 : 1) ||
                    reflected_multiply::dispatch_test_final_encodes != 1 ||
                    resumed.stats.fringe_gates !=
                        static_cast<std::uint64_t>(4 + ticks) *
                            static_cast<std::uint64_t>(remainder)) {
                    throw std::runtime_error(
                        "numeric fringe continuation failed");
                }
            }
        }
    }
}
static void check_cartier_continuation() {
    setenv("NUMBER_COMPILER_REV10_CARTIER", "1", 1);
    std::string cartier_seed = "9";
    while (cartier_seed.size() < kFirstCartierLength) {
        cartier_seed += '1';
    }
    cartier_seed += "807231";
    while (cartier_seed.size() < kSecondCartierLength) {
        cartier_seed += '1';
    }
    cartier_seed += '3';
    for (int multiplier : {2, kFiveMultiplier}) {
        const auto expected = literal(cartier_seed, {multiplier, 1024});
        for (int fault : {1, 2, 3}) {
            reflected_multiply::dense::macro_detail::cartier_fault = fault;
            reflected_multiply::dense::macro_detail::cartier_fault_start =
                kCartierFaultStart;
            const auto resumed = reflected_multiply::nth(
                cartier_seed, multiplier, 1024, "diagonal", 3);
            reflected_multiply::dense::macro_detail::cartier_fault = 0;
            if (resumed.digits != expected ||
                resumed.stats.macro_refusals != 1 ||
                resumed.stats.macro_bands != 4 ||
                resumed.stats.cartier_regions == 0 ||
                resumed.stats.tiles != 0) {
                throw std::runtime_error("forced Cartier continuation failed");
            }
        }
    }
}
static void check_incomplete_coverage() {
    setenv("NUMBER_COMPILER_REV10_CARTIER", "0", 1);
    reflected_multiply::dispatch_test_bad_coverage = true;
    bool rejected = false;
    try {
        (void)reflected_multiply::nth("73", 2, kBadCoverageTicks, "diagonal",
                                      3);
    } catch (const std::runtime_error &error) {
        rejected =
            std::string(error.what()) == "incomplete native macro coverage";
    }
    reflected_multiply::dispatch_test_bad_coverage = false;
    if (!rejected) {
        throw std::runtime_error("wrong complete-action coverage was accepted");
    }
}
int main() try {
    check_wave_receivers<2>();
    check_wave_receivers<kFiveMultiplier>();
    setenv("NUMBER_COMPILER_ENABLE_REV10_DENSE", "1", 1);
    setenv("NUMBER_COMPILER_REV10_MACRO", "1", 1);
    setenv("NUMBER_COMPILER_REV10_CARTIER", "1", 1);
    unsetenv("NUMBER_COMPILER_ENABLE_REV10_FRONT");
    check_dispatch_fallback();
    check_source_binding();
    check_numeric_continuation();
    check_cartier_continuation();
    check_incomplete_coverage();
    std::cout << "one source probe and exact packed fallback\n";
} catch (const std::exception &error) {
    std::cerr << error.what() << '\n';
    return 1;
}
