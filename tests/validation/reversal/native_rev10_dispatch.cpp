#include "rev10.hpp"

#include <array>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>

namespace rev10 {
std::array<int, 4> events{};
void dispatch_test_event(int event) {
    ++events[static_cast<std::size_t>(event)];
}
} // namespace rev10

int main() {
    setenv("NUMBER_COMPILER_ENABLE_REV10_DENSE", "1", 1);
    setenv("NUMBER_COMPILER_REV10_MACRO", "1", 1);
    setenv("NUMBER_COMPILER_REV10_CARTIER", "1", 1);
    unsetenv("NUMBER_COMPILER_ENABLE_REV10_FRONT");
    // Long enough to try Cartier, but the periodic graph does not close.
    std::string source;
    for (int i = 0; i < 512; ++i)
        source += "1234567890";
    source += '1';
    for (int multiplier : {2, 5}) {
        rev10::events = {};
        const auto attempted =
            rev10::nth(source, multiplier, 1024, "diagonal", 3);
        if (rev10::events[1] != 1 || rev10::events[2] != 1 ||
            rev10::events[3] != 1)
            throw std::runtime_error(
                "shared admission or fallback was not exercised");
        setenv("NUMBER_COMPILER_REV10_MACRO", "0", 1);
        const auto packed = rev10::nth(source, multiplier, 1024, "diagonal", 3);
        if (attempted.digits != packed.digits)
            throw std::runtime_error(
                "dispatch fallback changed the physical result");
        setenv("NUMBER_COMPILER_REV10_MACRO", "1", 1);
    }
    std::cout << "one source probe and exact packed fallback\n";
}
