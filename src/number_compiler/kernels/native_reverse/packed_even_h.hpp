#ifndef NUMBER_COMPILER_PACKED_EVEN_H_HPP
#define NUMBER_COMPILER_PACKED_EVEN_H_HPP

#include <cstdint>

namespace reflected_multiply::packed_even_h {
// Local interior action only: the caller owns source, exterior and chart.
struct Port {
    int c1;
    int c2;
    int r1;
    int r2;
};

struct Pair {
    std::uint8_t cell;
    Port low;
    Port high;
};

constexpr Pair pair(int previous, int current, int radix, int multiplier) {
    const int divisor = radix / multiplier;
    const int lp = previous % radix;
    const int hp = previous / radix;
    const int lo = current % radix;
    const int hi = current / radix;
    const int before = (multiplier * (hp % divisor)) + (lp / divisor);
    const int first = (multiplier * (lo % divisor)) + (hp / divisor);
    const int second = (multiplier * (hi % divisor)) + (lo / divisor);
    const int low = (first / divisor) + (multiplier * (before % divisor));
    const int high = (second / divisor) + (multiplier * (first % divisor));
    return {
        static_cast<std::uint8_t>(low + (radix * high)),
        {hp / divisor, first / divisor, hp % divisor, before % divisor},
        {lo / divisor, second / divisor, lo % divisor, first % divisor},
    };
}

// Mixed-radix encoding is <= radix^2-1; event chronology is caller-owned.
constexpr std::uint8_t token(const Port &port, int multiplier, int divisor) {
    return static_cast<std::uint8_t>(
        (((((port.c1 * multiplier) + port.c2) * divisor) + port.r1) * divisor) +
        port.r2);
}
constexpr Port decode(std::uint8_t encoded, int multiplier, int divisor) {
    int rest = encoded;
    const int r2 = rest % divisor;
    rest /= divisor;
    const int r1 = rest % divisor;
    rest /= divisor;
    const int c2 = rest % multiplier;
    const int c1 = rest / multiplier;
    return {c1, c2, r1, r2};
}
} // namespace reflected_multiply::packed_even_h
#endif
