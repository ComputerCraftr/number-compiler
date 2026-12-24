"""Exercise ordinary radix reversal and its bounded public arithmetic."""

import pytest

from number_compiler.sequences.even_reverse.core import nth, step


def test_canonical_reversal_and_divisor_families() -> None:
    assert step(6, 6, 3, max_bits=128) == 3
    assert step(13, 14, 2, max_bits=128) == 26
    assert nth(1, 12, 6, 3, max_steps=12, max_bits=128) == int("143510424133", 6)


def test_power_of_two_samples() -> None:
    for k in range(2, 8):
        for t in range(1, 4 * k):
            assert nth(1, t, 2**k, 2, max_steps=t, max_bits=32) == 2 ** (
                1 + (t - 1) % k
            )


@pytest.mark.parametrize("args", [(0, 5, 2), (0, 6, 4), (True, 6, 3)])
def test_invalid_input(args: tuple[int, int, int]) -> None:
    with pytest.raises((TypeError, ValueError)):
        step(*args, max_bits=128)


def test_budget_refusals() -> None:
    with pytest.raises(ValueError, match="step budget"):
        nth(1, 2, 6, 3, max_steps=1, max_bits=100)
    with pytest.raises(ValueError, match="state bit budget"):
        nth(1, 1, 6, 3, max_steps=1, max_bits=1)


def test_seed_one_phase_value_and_intermediate_caps(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.even_reverse import core

    value = 1
    expected: dict[int, int] = {}
    peak = 1
    for tick in range(1, 1587):
        value = step(value, 6, 3, max_bits=8192)
        peak = max(peak, value.bit_length())
        if tick in (1585, 1586):
            assert peak == value.bit_length()
            expected[tick] = value
    for tick, result in expected.items():
        for cap in (4096, 4097, 4098):
            if result.bit_length() <= cap:
                assert nth(1, tick, 6, 3, max_steps=tick, max_bits=cap) == result
            else:
                with pytest.raises(ValueError, match="state bit budget"):
                    nth(1, tick, 6, 3, max_steps=tick, max_bits=cap)

    def no_literal(*_args: object, **_kwargs: object) -> int:
        raise AssertionError("direct phase route not used")

    monkeypatch.setattr(core, "bounded_step", no_literal)
    assert nth(1, 1585, 6, 3, max_steps=1585, max_bits=4098) == expected[1585]
    with pytest.raises(ValueError, match="state bit budget"):
        nth(1, 10**9, 6, 3, max_steps=10**9, max_bits=4096)


def test_other_seed_retains_intermediate_cap() -> None:
    with pytest.raises(ValueError, match="state bit budget"):
        nth(2, 2, 6, 3, max_steps=2, max_bits=2)
    assert nth(2, 2, 6, 3, max_steps=2, max_bits=3) == 3


def test_seed_one_binary_block_power_matches_literal_append() -> None:
    from number_compiler.sequences.even_reverse.six_value import repeat_block

    for block in ("435120", "054501", "010545", "241314"):
        for count in (0, 1, 2, 3, 7, 8, 13, 31):
            expected = int("1" + block * count, 6)
            assert repeat_block(1, block, count, expected.bit_length()) == expected
            if count:
                with pytest.raises(ValueError, match="state bit budget"):
                    repeat_block(1, block, count, expected.bit_length() - 1)


def test_phase_rows_match_isabelle_source() -> None:
    import re
    from pathlib import Path

    from number_compiler.sequences.even_reverse.six_observer import SIX_PHASE_ROWS

    theory = (
        Path(__file__).resolve().parents[3]
        / "proofs/isabelle/families/even_reverse/word_actions/Even_Reverse_Six_Physical.thy"
    ).read_text()
    for phase, row in enumerate(SIX_PHASE_ROWS):
        match = re.search(rf'lemma six_seed_phase_{phase}:\s*"([^\"]+)"', theory)
        assert match is not None
        lists = re.findall(r"\(\[([0-9, ]+)\]::nat list\)", match.group(1))
        assert len(lists) == 5
        words = tuple("".join(re.findall(r"\d+", item)) for item in lists)
        assert words == ("1", *row)
