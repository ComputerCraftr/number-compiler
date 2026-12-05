from __future__ import annotations

import pytest

from number_compiler.arithmetic.contracts.input_validation import is_object_tuple
from number_compiler.arithmetic.fields.dyadic_readout import DyadicReadout
from number_compiler.sequences.five_reverse import dyadic_residue
from number_compiler.sequences.five_reverse.dyadic_residue import (
    five_reverse_dyadic_residue,
)
from number_compiler.sequences.five_reverse.term import FiveReverseTerm
from tests.support.private_attributes import private_test_attribute


def _literal(seed: int, count: int) -> list[int]:
    rows = [seed]
    for _ in range(count):
        rows.append(5 * int(str(rows[-1])[::-1]))
    return rows


def test_contractions_raise_backward_precision_and_preserve_normalization() -> None:
    rows = _literal(111221913710, 14)
    growth = [len(str(rows[i + 1])) - len(str(rows[i])) for i in range(0, 14, 2)]
    assert growth == [-1, 0, -1, 0, -1, 0, -1]
    assert rows[14] == 26836572740

    bits = [18]
    actions = [DyadicReadout(250, 1 - g, 5 ** (1 - g)) for g in growth]
    for action in reversed(actions):
        bits.append(action.input_bits(bits[-1]))
    assert bits[-1] == 22
    value = rows[0] % (1 << bits[-1])
    for i, (action, precision, inlet) in enumerate(
        zip(actions, bits[-2::-1], bits[:0:-1], strict=True)
    ):
        correction = int("".join(str(int(d) // 2) for d in str(rows[2 * i])))
        value = action.apply(
            value,
            -495 * correction,
            output_bits=precision,
            input_bits=inlet,
            correction_bits=action.numerator_bits(precision),
        )
    assert value == 105028
    with pytest.raises(ValueError, match="insufficient"):
        actions[0].apply(0, 0, output_bits=21, input_bits=19, correction_bits=23)
    with pytest.raises(ValueError, match="not exactly divisible"):
        actions[0].apply(0, 1, output_bits=21, input_bits=22, correction_bits=23)
    assert (
        five_reverse_dyadic_residue(rows[0], 14, 18, max_steps=14, max_state_bits=4096)
        is None
    )


@pytest.mark.parametrize("seed", [1, 168, 196])
def test_correction_only_truncation_matches_384_literal_endpoints(seed: int) -> None:
    rows = _literal(seed, 384)
    correction = private_test_attribute(dyadic_residue, "_correction_suffix")
    assert callable(correction)
    for tick in range(257, 385):

        def read(index: int, places: int, target: int = tick) -> int:
            assert index < target
            modulus: int = 10**places
            return rows[index] % modulus

        result: object = correction(read, tick, 18, max_places=128, max_pairs=128)
        assert is_object_tuple(result) and result
        assert result[0] == rows[tick] % (1 << 18)


def test_source_h_correction_issuance_matches_literal() -> None:
    result = five_reverse_dyadic_residue(
        196, 160, 18, max_steps=4096, max_state_bits=4096
    )
    assert result is not None
    assert result[0] == _literal(196, 160)[160] % (1 << 18)
    assert (
        five_reverse_dyadic_residue(196, 160, 18, max_steps=159, max_state_bits=4096)
        is None
    )
    assert (
        five_reverse_dyadic_residue(196, 160, 18, max_steps=4096, max_state_bits=68)
        is None
    )


def test_term_selects_corrections_and_keeps_exact_fallback(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    source = 111221913710
    with FiveReverseTerm(source, 14) as term:
        assert term.dyadic_residue(18, correction_suffix=True) == 105028

    def forbidden(_: FiveReverseTerm) -> int:
        raise AssertionError("an admitted correction suffix needs no endpoint")

    monkeypatch.setattr(FiveReverseTerm, "_endpoint_value", forbidden)
    with FiveReverseTerm(196, 160) as term:
        assert term.dyadic_residue(18, correction_suffix=True) == 106752
