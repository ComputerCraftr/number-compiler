// Independent whole-integer oracle for the fixed-width staircase ring.
#include <cstdint>
#include <iostream>

namespace {
using Word = std::uint64_t;
constexpr Word modulus = 9'999'999'999;
constexpr Word anchor = 9'876'543'210;
constexpr Word period = 39'591'935;

Word reversed(Word value) {
    Word result = 0;
    for (int digit = 0; digit < 10; ++digit) {
        result = 10 * result + value % 10;
        value /= 10;
    }
    return result;
}

Word sheet(Word value) {
    value *= 2;
    return reversed(value >= modulus ? value - modulus : value);
}

Word symmetry(Word value) {
    return (10 * (modulus - sheet(value))) % modulus;
}
}  // namespace

int main() {
    Word current = anchor;
    for (Word phase = 1; phase <= period; ++phase) {
        current = sheet(sheet(current));
        if (current == anchor && phase != period) {
            return 1;
        }
        if (phase == 4'317'223 && current != 6'158'370'492) {
            return 2;
        }
        if (phase == 19'795'968 &&
            (current != 7'531'964'208 || current != symmetry(anchor))) {
            return 3;
        }
        if (phase == 24'113'190 && current != 5'296'307'418) {
            return 4;
        }
    }
    if (current != anchor) {
        return 5;
    }
    for (int sheet_index = 0; sheet_index < 43; ++sheet_index) {
        current = symmetry(current);
    }
    if (current != 1'261'089'144) {
        return 6;
    }
    std::cout << period << '\n';
}
