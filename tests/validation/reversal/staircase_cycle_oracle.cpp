// Independent whole-integer oracle for the fixed-width staircase ring.
#include <cstdint>
#include <iostream>

namespace {
using Word = std::uint64_t;
constexpr Word modulus = 9'999'999'999;
constexpr Word anchor = 9'876'543'210;
constexpr Word period = 39'591'935;
constexpr int decimal_digits = 10;
constexpr Word decimal_radix = 10;
constexpr Word first_checkpoint_phase = 4'317'223;
constexpr Word first_checkpoint_value = 6'158'370'492;
constexpr Word symmetry_checkpoint_phase = 19'795'968;
constexpr Word symmetry_checkpoint_value = 7'531'964'208;
constexpr Word third_checkpoint_phase = 24'113'190;
constexpr Word third_checkpoint_value = 5'296'307'418;
constexpr int symmetry_applications = 43;
constexpr Word final_symmetry_value = 1'261'089'144;
enum ExitCode : std::uint8_t {
    early_cycle = 1,
    first_mismatch,
    symmetry_mismatch,
    third_mismatch,
    cycle_mismatch,
    final_mismatch,
};

Word reversed(Word value) {
    Word result = 0;
    for (int digit = 0; digit < decimal_digits; ++digit) {
        result = (decimal_radix * result) + (value % decimal_radix);
        value /= decimal_radix;
    }
    return result;
}

Word sheet(Word value) {
    value *= 2;
    return reversed(value >= modulus ? value - modulus : value);
}

Word symmetry(Word value) {
    return (decimal_radix * (modulus - sheet(value))) % modulus;
}
} // namespace

int main() {
    Word current = anchor;
    for (Word phase = 1; phase <= period; ++phase) {
        current = sheet(sheet(current));
        if (current == anchor && phase != period) {
            return early_cycle;
        }
        if (phase == first_checkpoint_phase &&
            current != first_checkpoint_value) {
            return first_mismatch;
        }
        if (phase == symmetry_checkpoint_phase &&
            (current != symmetry_checkpoint_value ||
             current != symmetry(anchor))) {
            return symmetry_mismatch;
        }
        if (phase == third_checkpoint_phase &&
            current != third_checkpoint_value) {
            return third_mismatch;
        }
    }
    if (current != anchor) {
        return cycle_mismatch;
    }
    for (int sheet_index = 0; sheet_index < symmetry_applications;
         ++sheet_index) {
        current = symmetry(current);
    }
    if (current != final_symmetry_value) {
        return final_mismatch;
    }
    std::cout << period << '\n';
}
