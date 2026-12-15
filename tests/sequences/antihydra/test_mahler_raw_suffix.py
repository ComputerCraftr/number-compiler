"""Independent integer controls for the raw decimal suffix action."""

from __future__ import annotations

from typing import cast

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.antihydra.mahler_raw_suffix import raw_suffix_action
from tests.support.semantic_oracles import literal_digit_matrix


@pytest.mark.parametrize("width", (7, 8, 12, 20, 40, 128))
def test_raw_suffix_source_and_next(width: int) -> None:
    for exponent in (width, width + 1, width + 13, 10**200 + 7):
        for split in (1, width // 2, width - 1):
            ledger = ResourceLedger()
            result = raw_suffix_action(exponent, width, split, ledger=ledger)
            raw = cast(int, pow(15, exponent, 10**width))
            following = 15 * raw
            digits = str(raw).zfill(width)
            next_digits = str(following % 10**width).zfill(width)
            assert result.digits == digits
            assert result.next_digits == next_digits
            assert result.split_carry == 15 * (raw % 10**split) // 10**split
            assert result.outgoing_carry == following // 10**width
            assert result.matrix_mod5 == literal_digit_matrix(digits, 5).entries
            assert result.matrix_mod25 == literal_digit_matrix(digits, 25).entries
            assert (
                result.next_matrix_mod5 == literal_digit_matrix(next_digits, 5).entries
            )
            assert (
                result.next_matrix_mod25
                == literal_digit_matrix(next_digits, 25).entries
            )
            assert result.work_units > 2 * width
            assert ledger.nodes == ledger.entries == 0


def test_half_period_changes_high_digit_and_carry() -> None:
    first = raw_suffix_action(7, 7, 6, ledger=ResourceLedger())
    second = raw_suffix_action(11, 7, 6, ledger=ResourceLedger())
    assert (first.digits, second.digits) == ("0859375", "5859375")
    assert first.matrix_mod5 == second.matrix_mod5 == (4, 3, 3, 2)
    assert first.matrix_mod25 != second.matrix_mod25
    assert (first.outgoing_carry, second.outgoing_carry) == (1, 8)


def test_alternate_unit_phase_witness() -> None:
    # Lift the exponent for 5**ell == -3 modulo each successive power of 2.
    for width in range(7, 25):
        ell = 0
        for bit in range(width - 2):
            modulus = 1 << (bit + 3)
            if pow(5, ell, modulus) != (-3) % modulus:
                ell += 1 << bit
        assert pow(5, ell, 1 << width) == (-3) % (1 << width)
        for exponent in (width, width + 1, width + 19):
            parity = -1 if exponent & 1 else 1
            unit = parity * pow(5, (ell + 1) * exponent - width, 1 << width)
            assert 5**width * (unit % (1 << width)) == int(
                raw_suffix_action(exponent, width, 1, ledger=ResourceLedger()).digits
            )


def test_refusal_and_workspace_rollback() -> None:
    ledger = ResourceLedger()
    with pytest.raises(BlockContextBudgetExceeded):
        raw_suffix_action(1000, 30, 10, ledger=ledger, max_work=1)
    assert ledger.nodes == ledger.entries == 0
    with pytest.raises(BlockContextBudgetExceeded):
        raw_suffix_action(1000, 30, 10, ledger=ledger, max_work=0)
    assert ledger.nodes == ledger.entries == 0
    for arguments in ((6, 7, 1), (7, 7, 0), (7, 7, 7), (129, 129, 1)):
        with pytest.raises(ValueError):
            raw_suffix_action(*arguments, ledger=ledger)


def test_full_and_half_phase_keep_the_correct_receiving_ports() -> None:
    for width in range(7, 129):
        period = 1 << (width - 4)
        exponent = 10**200 + width
        ledger = ResourceLedger()
        current, quarter, half, full = (
            raw_suffix_action(exponent + offset, width, width - 1, ledger=ledger)
            for offset in (0, period // 4, period // 2, period)
        )
        assert full.digits == current.digits
        assert full.next_digits == current.next_digits
        assert full.outgoing_carry == current.outgoing_carry
        assert half.digits[1:] == current.digits[1:]
        assert abs(int(half.digits[0]) - int(current.digits[0])) == 5
        assert half.matrix_mod5 == current.matrix_mod5
        assert half.matrix_mod25 != current.matrix_mod25
        assert half.outgoing_carry != current.outgoing_carry
        assert quarter.matrix_mod5 != current.matrix_mod5
        assert quarter.digits[2:] == current.digits[2:]
        assert int(current.digits) == pow(15, exponent, 10**width)
        assert ledger.nodes == ledger.entries == 0
