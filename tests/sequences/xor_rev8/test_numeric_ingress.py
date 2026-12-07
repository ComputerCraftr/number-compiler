"""Literal controls for numeric octal source acquisition."""

from __future__ import annotations

import pytest

from number_compiler.arithmetic.fields.radix import packed_octal_digits
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.xor_rev8.contact import issue_contact
from number_compiler.sequences.xor_rev8.fixed_chart import issue_fixed_chart
from number_compiler.sequences.xor_rev8.growing_cartier import issue_growing_cartier
from number_compiler.sequences.xor_rev8.padded_pair import issue_padded_pair
from number_compiler.sequences.xor_rev8.spatial_rows import issue_spatial_word
from tests.sequences.xor_rev8.literal import xor_oct_step


def test_packed_octal_ingress_keeps_byte_and_digit_boundaries() -> None:
    from random import Random

    random = Random(9247)
    values = [0, 1, 7, 8]
    for width in range(1, 129):
        values.extend(((1 << width) - 1, 1 << width, random.getrandbits(width)))
    values.extend((1 << 12288, random.getrandbits(12288)))
    for value in values:
        assert packed_octal_digits(value) == bytearray(
            int(digit) for digit in format(value, "o")[::-1]
        )
    for value in (-1, True):
        with pytest.raises(ValueError, match="nonnegative exact integer"):
            packed_octal_digits(value)


def _band(value: int, start: int, count: int) -> tuple[int, ...]:
    word = format(value, "o")[::-1].ljust(start + count, "0")
    return tuple(int(digit) for digit in word[start : start + count])


def test_numeric_fixed_and_growing_chart_ports() -> None:
    fixed_seed = int("1036303230520542", 8)
    ledger = ResourceLedger()
    fixed = issue_fixed_chart(fixed_seed, 128, ledger)
    assert fixed is not None
    assert fixed.frame == tuple(int(digit) for digit in "1036303230520542")
    value = fixed_seed
    for tick in range(8):
        assert fixed.band(tick, 0, fixed.width + 2, ledger) == _band(
            value, 0, fixed.width + 2
        )
        value = xor_oct_step(value, 2)

    growing_word = "1" + "203456" * 43 + "4"
    growing_seed = int(growing_word, 8)
    growing = issue_growing_cartier(growing_seed)
    assert growing is not None
    value = growing_seed
    for tick in range(4):
        assert growing.bit_length(tick) == value.bit_length()
        for start in (0, len(growing_word) // 2, len(growing_word) - 4):
            assert growing.band(tick, start, 8, ledger) == _band(value, start, 8)
        value = xor_oct_step(value, 2)


def test_numeric_padded_and_contact_sources_preserve_physical_width() -> None:
    ledger = ResourceLedger()
    scratch = ledger.register("numeric-octal-source-work", "temporary_work")
    word = "410203" + "0" * 1024
    seed = int(word, 8)
    padded = issue_padded_pair(seed, 3 * len(word), ledger, scratch=scratch)
    assert padded is not None
    assert padded.frame == tuple(int(digit) for digit in "410203")
    value = seed
    for tick in range(5):
        assert padded.bit_length(tick) == value.bit_length()
        for start in (0, len(word) - 8):
            assert padded.band(tick, start, 8, ledger) == _band(value, start, 8)
        value = xor_oct_step(value, 2)

    width = 1024
    digits = [0] * width
    digits[-1] = 1
    digits[-9] = 6
    for station in (20, 41, 53):
        digits[-1 - station] = 1
    contact_seed = sum(digit << (3 * index) for index, digit in enumerate(digits))
    contact = issue_contact(contact_seed, 16, ledger, scratch)
    assert contact is not None
    assert contact.width == width
    value = contact_seed
    for tick in range(5):
        assert contact.bit_length(tick) == value.bit_length()
        for start in (0, width - 8):
            assert contact.band(tick, start, 8, ledger) == _band(value, start, 8)
        value = xor_oct_step(value, 3)
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("multiplier", (2, 3))
def test_numeric_spatial_ingress_matches_long_literal_row(multiplier: int) -> None:
    word = "701234567" + "76525243" * 128 + "525217257"
    seed = int(word[::-1], 8)
    ledger = ResourceLedger()
    scratch = ledger.register("numeric-octal-spatial-work", "temporary_work")
    issued = issue_spatial_word(
        seed, 4, multiplier, 4 * len(word), ledger, scratch, automatic=False
    )
    assert issued is not None
    try:
        value = seed
        for _ in range(4):
            value = xor_oct_step(value, multiplier)
        assert issued.bit_length == value.bit_length()
        for start in (0, 400, (value.bit_length() + 2) // 3 - 8):
            assert issued.band(start, 8) == _band(value, start, 8)
    finally:
        issued.action.dispose()
        issued.arena.dispose()
    assert ledger.nodes == ledger.entries == 0
