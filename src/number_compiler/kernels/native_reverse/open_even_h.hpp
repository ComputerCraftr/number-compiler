#ifndef NUMBER_COMPILER_OPEN_EVEN_H_HPP
#define NUMBER_COMPILER_OPEN_EVEN_H_HPP

#include "packed_even_h.hpp"
#include <cstddef>
#include <string>
#include <string_view>

namespace open_even_h {
struct Response {
    std::string digits;
    std::string ports;
    unsigned pairs{};
};

// The caller validates each digit and the open-window geometry first.
inline Response apply(std::string_view data, int radix, int multiplier,
                      bool emit_ports) {
    Response response;
    response.digits.reserve(data.size() - 2U);
    if (emit_ports) {
        response.ports.reserve(data.size() - 2U);
    }
    const int divisor = radix / multiplier;
    const auto digit = [data](std::size_t index) {
        return static_cast<int>(static_cast<unsigned char>(data[index]));
    };
    const auto emit = [&](const reflected_multiply::packed_even_h::Pair &pair,
                          bool high) {
        response.digits.push_back(
            static_cast<char>(high ? pair.cell / radix : pair.cell % radix));
        if (emit_ports) {
            const auto &port = high ? pair.high : pair.low;
            response.ports.push_back(
                static_cast<char>(reflected_multiply::packed_even_h::token(
                    port, multiplier, divisor)));
        }
    };
    std::size_t index = 0;
    for (; index + 3U < data.size(); index += 2U) {
        const auto pair = reflected_multiply::packed_even_h::pair({
            digit(index) + (radix * digit(index + 1U)),
            digit(index + 2U) + (radix * digit(index + 3U)),
            radix,
            multiplier,
        });
        ++response.pairs;
        emit(pair, false);
        emit(pair, true);
    }
    if (index + 2U < data.size()) {
        const auto pair = reflected_multiply::packed_even_h::pair({
            digit(index) + (radix * digit(index + 1U)),
            digit(index + 2U),
            radix,
            multiplier,
        });
        ++response.pairs;
        emit(pair, false);
    }
    return response;
}
} // namespace open_even_h
#endif
