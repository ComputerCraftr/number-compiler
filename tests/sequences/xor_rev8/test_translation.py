"""Independent octal controls for source-issued XOR3 translations."""

import pytest

from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.xor_rev8.translation import issue_translation


def _next(value: int) -> int:
    backwards = int(format(value, "o")[::-1], 8)
    return value ^ (3 * backwards)


def _literal_digits(value: int, start: int, count: int) -> tuple[int, ...]:
    digits = format(value, "o")[::-1]
    return tuple(
        int(digits[i]) if i < len(digits) else 0 for i in range(start, start + count)
    )


def test_seed_one_startup_and_large_translation() -> None:
    ledger = ResourceLedger()
    source = issue_translation(1, ledger)
    assert source is not None
    value = 1
    for index in range(64):
        assert source.value(index, ledger) == value
        assert source.bit_length(index) == value.bit_length()
        assert source.band(index, 0, 30, ledger) == _literal_digits(value, 0, 30)
        value = _next(value)
    index = 10**100 + 2
    low = (index - 3) // 2 + 1
    assert source.band(index, 0, 5, ledger) == (3, 0, 0, 0, 0)
    assert source.band(index, low - 1, 3, ledger) == (0, 1, 0)
    assert source.bit_length(index) == 3 * low + 1


def test_all_short_admitted_motifs_match_literal_pairs() -> None:
    checked = 0
    for motif in range(1, 8**4):
        word = tuple(map(int, format(motif, "o")))
        if word[-1] == 0 or any(digit > 2 for digit in word):
            continue
        if any(left & right for left, right in zip(word, word[1:], strict=False)):
            continue
        for padding in (len(word), len(word) + 1):
            value = motif << (3 * padding)
            ledger = ResourceLedger()
            source = issue_translation(value, ledger)
            assert source is not None
            for index in range(16):
                assert source.bit_length(index) == value.bit_length()
                assert source.band(index, 0, 24, ledger) == _literal_digits(
                    value, 0, 24
                )
                assert source.value(index, ledger) == value
                value = _next(value)
                checked += 1
    assert checked == 768


def test_aperiodic_source_persists_across_high_and_low_seams() -> None:
    # A binary Thue-Morse word, separated by zeros, satisfies the adjacent-bit guard.
    bits = tuple(index.bit_count() % 2 + 1 for index in range(160))
    word = "0".join(map(str, bits))
    seed = int(word, 8) << (3 * len(word))
    ledger = ResourceLedger()
    source = issue_translation(seed, ledger)
    assert source is not None
    high = tuple(map(int, word[::-1]))
    correction = tuple(3 * digit for digit in reversed(high))
    index = 2 * 10**40 + 1
    offset = len(word) + index // 2
    assert source.band(index, 0, len(word), ledger) == correction
    assert source.band(index, offset, len(word), ledger) == high
    assert source.band(index, offset - 2, 4, ledger) == (0, 0, high[0], high[1])
    assert (
        ledger.counters["xor_rev8_translation_motif_digit_reads"] == 2 * len(word) + 2
    )
    assert source.value(1, ledger) == seed ^ (3 * int(word[::-1], 8))


@pytest.mark.parametrize("seed", [0, 2, 8 * 0o11, 8**2 * 0o22, 8**3 * 0o13])
def test_invalid_padding_or_motif_is_not_admitted(seed: int) -> None:
    assert issue_translation(seed, ResourceLedger()) is None


def test_bad_inputs_are_rejected() -> None:
    ledger = ResourceLedger()
    source = issue_translation(1, ledger)
    assert source is not None
    for args in ((-1, 0, 1), (0, -1, 1), (0, 0, 0)):
        with pytest.raises(ValueError):
            source.band(*args, ledger)
    with pytest.raises(ValueError):
        issue_translation(-1, ledger)
    with pytest.raises(ValueError):
        source.bit_length(-1)
