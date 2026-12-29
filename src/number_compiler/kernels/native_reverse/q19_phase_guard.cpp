#include "causal_add.hpp"
#include "q19_guard98.hpp"
#include <cstdint>
#include <stdexcept>
#include <vector>

namespace causal_add {
namespace {
constexpr int max_returns = 512;
constexpr int max_samples = 8192;
constexpr int pair_radix = 19;
void validate(const std::vector<std::uint8_t> &source, bool required) {
    if (required && source.empty()) {
        throw std::invalid_argument("empty phase guard source");
    }
    for (const auto symbol : source) {
        if (symbol >= pair_radix) {
            throw std::invalid_argument("invalid guard source coefficient");
        }
    }
}
void validate_limits(int returns, std::uint64_t cap) {
    if (returns < 1 || returns > max_returns || cap < 1 || cap > max_samples) {
        throw std::invalid_argument(
            "native border guard exceeds its finite limits");
    }
}
} // namespace

GuardResult guard98_profile(const std::vector<std::uint8_t> &interior,
                            int returns, bool endpoint, std::uint64_t node_cap,
                            bool fused) {
    validate_limits(returns, node_cap);
    validate(interior, true);
    guard98_detail::Guard compiler(2 * returns, endpoint, node_cap);
    return compiler.profile(interior, 2 * returns, fused);
}

GuardResult guard98_grammar(const std::vector<std::uint8_t> &prefix,
                            const std::vector<GrammarNode> &program,
                            const std::vector<std::uint8_t> &suffix,
                            int returns, bool endpoint,
                            std::uint64_t node_cap) {
    validate_limits(returns, node_cap);
    validate(prefix, true);
    validate(suffix, false);
    guard98_detail::Guard compiler(2 * returns, endpoint, node_cap);
    return compiler.grammar(prefix, program, suffix, 2 * returns);
}
} // namespace causal_add
