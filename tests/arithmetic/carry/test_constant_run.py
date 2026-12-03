"""Independent literal controls for source-aligned constant carry runs."""

import pytest

from number_compiler.arithmetic.carry.constant_run import constant_run


@pytest.mark.parametrize(
    ("base", "multiplier", "xor"),
    ((8, 2, True), (8, 3, True), (10, 2, False), (10, 5, False)),
)
def test_all_inlet_and_digit_runs_match_literal_columns(
    base: int, multiplier: int, xor: bool
) -> None:
    for reflected in range(base):
        for source in range(base if xor else 1):
            for inlet in range(multiplier):
                for length in (1, 2, 3, 4, 8, 17):
                    carry = inlet
                    output: list[int] = []
                    for _ in range(length):
                        carry, digit = divmod(multiplier * reflected + carry, base)
                        output.append(digit ^ source if xor else digit)
                    result = constant_run(
                        base,
                        multiplier,
                        reflected,
                        inlet,
                        length,
                        xor_digit=source if xor else None,
                    )
                    assert result.prefix + (
                        result.digit,
                    ) * result.repetitions == tuple(output)
                    assert result.carry == carry
                    assert result.extent == max(
                        (index for index, value in enumerate(output, 1) if value),
                        default=0,
                    )
                    assert result.evaluations <= 4


@pytest.mark.parametrize(
    ("base", "multiplier", "xor"),
    ((8, 2, True), (8, 3, True), (10, 2, False), (10, 5, False)),
)
def test_astronomical_run_has_bounded_carry_work(
    base: int, multiplier: int, xor: bool
) -> None:
    length = 10**120
    for reflected in range(base):
        for inlet in range(multiplier):
            result = constant_run(
                base, multiplier, reflected, inlet, length, xor_digit=0 if xor else None
            )
            assert len(result.prefix) + result.repetitions == length
            assert result.evaluations <= 4
            assert (multiplier * reflected + result.carry) // base == result.carry
            assert result.extent in (0, length) or result.extent <= len(result.prefix)


def test_invalid_ports_and_nonbinary_xor_are_refused() -> None:
    with pytest.raises(ValueError):
        constant_run(10, 2, 0, 0, 10, xor_digit=1)
    with pytest.raises(ValueError):
        constant_run(8, 2, 0, 2, 10)
    with pytest.raises(ValueError):
        constant_run(8, 2, 0, 0, True)
    with pytest.raises(ValueError):
        constant_run(8, 2, 8, 0, 1)


@pytest.mark.parametrize(
    ("base", "multiplier", "source_text", "first_text", "second_width"),
    (
        (8, 2, "1060", "462", 3),
        (8, 2, "1270", "432", 2),
        (8, 3, "1013", "10310", 5),
        (8, 3, "1023", "10620", 3),
        (10, 2, "5001", "2010", 3),
        (10, 2, "5201", "2050", 4),
        (10, 5, "2001", "5010", 3),
        (10, 5, "2101", "5060", 4),
    ),
)
def test_successor_keeps_low_zeroes_and_realigns_after_physical_trim(
    base: int,
    multiplier: int,
    source_text: str,
    first_text: str,
    second_width: int,
) -> None:
    """Use the literal next integer to check the two ordered reflection widths."""
    source = int(source_text, base)
    for expected_text in (first_text, None):
        word = format(source, "o" if base == 8 else "d")
        digits = tuple(map(int, word[::-1]))
        carry = 0
        emitted: list[int] = []
        for left, right in zip(digits, reversed(digits), strict=True):
            run = constant_run(
                base, multiplier, right, carry, 1, xor_digit=left if base == 8 else None
            )
            emitted.extend(run.prefix)
            emitted.extend((run.digit,) * run.repetitions)
            carry = run.carry
        if carry:
            emitted.append(carry)
        while len(emitted) > 1 and emitted[-1] == 0:
            emitted.pop()
        output = sum(digit * base**index for index, digit in enumerate(emitted))
        reflected = int(word[::-1], base)
        literal = (
            source ^ (multiplier * reflected) if base == 8 else multiplier * reflected
        )
        assert output == literal
        next_word = format(output, "o" if base == 8 else "d")
        if expected_text is not None:
            assert next_word == expected_text
        else:
            assert len(next_word) == second_width
        source = output
