#include "causal_add.hpp"
#include "wide_laurent.hpp"
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <vector>
namespace causal_add {
using U = std::uint64_t;
using Word = std::vector<std::uint8_t>;
static void require(bool ok, const char *message) {
    if (!ok) {
        throw std::runtime_error(message);
    }
}
LaurentProjection project_laurent(const std::string &source, U steps) {
    require(!source.empty() && steps <= 16384 && source.size() <= 20000 - steps,
            "invalid Laurent source extent");
    require(source.front() != '0' || source.size() == 1,
            "noncanonical Laurent source");
    LaurentProjection out;
    Word half(source.size() / 2);
    for (std::size_t i = 0; i < source.size(); ++i) {
        int a = source[i] - '0', b = source[source.size() - 1 - i] - '0';
        require(a >= 0 && a <= 9 && b >= 0 && b <= 9,
                "invalid Laurent source digit");
        out.source = wide::mod((10 * out.source) + a);
        out.source_reverse = wide::mod((10 * out.source_reverse) + b);
        if (i < half.size()) {
            half[i] = static_cast<std::uint8_t>(a + b);
        }
    }
    out.forward = out.first = out.source;
    out.reverse = out.source_reverse;
    if (source == "0" || (steps == 0U)) {
        return out;
    }
    int center = ((source.size() % 2) != 0U) ? source[half.size()] - '0' : -1;
    wide::advance_weighted(half, center, steps, out);
    return out;
}
} // namespace causal_add
