"""Compare canonical physical words with the shipped ordinary radix step."""

from itertools import product

from number_compiler.sequences.even_reverse.core import step


def test_base_six_digit_action_matches_owner() -> None:
    for width in range(1, 5):
        for word in product(range(6), repeat=width):
            if width > 1 and word[0] == 0:
                continue
            value = 0
            carry = 0
            emitted: list[int] = []
            for digit in word:
                value = 6 * value + digit
                carry, output = divmod(3 * digit + carry, 6)
                emitted.append(output)
            result = carry
            for digit in reversed(emitted):
                result = 6 * result + digit
            assert step(value, 6, 3, max_bits=32) == result
