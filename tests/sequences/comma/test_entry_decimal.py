"""Independent decimal arithmetic controls for authenticated Entry cut consumers."""

from __future__ import annotations

import json
from hashlib import sha256
from pathlib import Path
from random import Random

import pytest

from number_compiler.sequences.comma.entry_decimal import (
    compact_locator_carry,
    entry_offset_cut,
    grammar_locator_carry,
    rational_low_parts,
)
from number_compiler.sequences.comma.source_cycle_store import (
    registered_source_cycle_release,
)
from number_compiler.sequences.comma.source_descriptor_candidate import (
    parse_compact_round,
)
from number_compiler.sequences.comma.source_sector_candidate import (
    EntrySector,
    sector_duration_and_cut,
)


def _no_charge(_: int) -> None:
    pass


def _entries() -> list[EntrySector]:
    root = Path(__file__).parents[3]
    payload = (
        root / "src/number_compiler/kernels/comma_source_cycle_v4.json"
    ).read_bytes()
    admission = registered_source_cycle_release()
    assert admission is not None
    assert sha256(payload).hexdigest() == admission.artifact_sha256
    rows = json.loads(payload)["recipes"]["rounds"]
    sectors: dict[EntrySector, None] = {}
    for row in rows:
        programs = parse_compact_round(row)[1][1]
        for value in programs.values():
            if isinstance(value, EntrySector):
                sectors[value] = None
    return list(sectors)


def _check_entry_actions(entries: list[EntrySector]) -> None:
    negative = False
    for sector in entries:
        exponent = sector.phase if sector.phase >= 5 else sector.phase + 924
        places = exponent + sector.delta
        scale = 10**places
        entry_end = (
            (scale - sector.offset - sector.headroom) // sector.period
        ) * sector.cycle_length
        for cut in {0, 1, sector.cycle_length - 1, entry_end // 2, entry_end}:
            receipt = entry_offset_cut(
                sector, exponent, cut, charge_work=_no_charge, charge_bits=_no_charge
            )
            assert receipt is not None
            _, expected = sector_duration_and_cut(
                sector, exponent, cut, charge_work=_no_charge, charge_bits=_no_charge
            )
            assert receipt.value() == expected
            negative |= receipt.beta < 0
            for position in {0, 1, places // 2, max(0, places - 8), places, places + 2}:
                digits = receipt.word(
                    position, 16, charge_work=_no_charge, charge_bits=_no_charge
                )
                reference = expected // 10**position
                reference_digits: list[int] = []
                for _ in range(16):
                    reference, digit = divmod(reference, 10)
                    reference_digits.append(digit)
                assert digits == tuple(reference_digits)
                packed = receipt.packed16(
                    position, charge_work=_no_charge, charge_bits=_no_charge
                )
                assert packed == sum(digit << (4 * i) for i, digit in enumerate(digits))
        assert (
            entry_offset_cut(
                sector,
                exponent,
                entry_end + 1,
                charge_work=_no_charge,
                charge_bits=_no_charge,
            )
            is None
        )
    assert negative


def test_checked_entry_actions_at_leading_digits_and_phase_wrap() -> None:
    entries = _entries()
    selected = {
        (sector.leading, sector.phase): sector
        for sector in reversed(entries)
        if sector.phase in (4, 5, 923)
    }
    assert set(selected) == {
        (leading, phase) for leading in range(1, 10) for phase in (4, 5, 923)
    }
    _check_entry_actions(list(selected.values()))


@pytest.mark.exhaustive
def test_checked_entry_actions_match_exact_sector_boundaries_and_decimal_windows() -> (
    None
):
    entries = _entries()
    assert len(entries) > 100
    _check_entry_actions(entries)


def test_signed_sparse_and_grammar_carries_match_literal_integer_arithmetic() -> None:
    rng = Random(460)
    gates = changes = 0
    for _ in range(20_000):
        places = rng.randrange(0, 40)
        exponent = rng.randrange(places, places + 50)
        denominator = rng.randrange(1, 500)
        coefficient = rng.randrange(-1000, 1001)
        offset = rng.randrange(-(10**20), 10**20)
        offset -= (coefficient * pow(10, exponent, denominator) + offset) % denominator
        index = rng.randrange(0, 10**45)
        multiplier = rng.randrange(0, 100)
        beta = rng.randrange(-5000, 5001)
        scale = 10**places
        literal = (coefficient * 10**exponent + offset) // denominator
        entry_parts = rational_low_parts(
            coefficient,
            offset,
            denominator,
            exponent,
            places,
            charge_work=_no_charge,
            charge_bits=_no_charge,
        )
        assert (
            entry_parts[0] * scale + entry_parts[1]
        ) // denominator == literal % scale
        index_parts = (0, denominator * (index % scale))
        expected = (multiplier * (index % scale - literal % scale) + beta) // scale
        assert (
            compact_locator_carry(
                index_parts,
                entry_parts,
                places,
                multiplier,
                beta,
                denominator,
                charge_work=_no_charge,
                charge_bits=_no_charge,
            )
            == expected
        )
        product = denominator * multiplier * (index % scale)
        quotient, remainder = divmod(product, scale)
        called = False

        def compare(
            threshold: int,
            complement: bool,
            scale_value: int = scale,
            remainder_value: int = remainder,
        ) -> bool:
            nonlocal called
            called = True
            if complement:
                return scale_value - remainder_value <= threshold
            return remainder_value >= threshold

        actual = grammar_locator_carry(
            quotient,
            entry_parts,
            places,
            multiplier,
            beta,
            denominator,
            compare,
            charge_work=_no_charge,
            charge_bits=_no_charge,
        )
        assert actual == expected
        gates += called
        if called:
            changes += (
                actual
                != (
                    quotient
                    + (denominator * beta - multiplier * entry_parts[1]) // scale
                    - multiplier * entry_parts[0]
                )
                // denominator
            )
    assert gates > 0 and changes > 0


def test_signed_tie_requests_the_discarded_remainder_only_when_needed() -> None:
    calls: list[tuple[int, bool]] = []

    def compare(threshold: int, complement: bool) -> bool:
        calls.append((threshold, complement))
        return 2 >= threshold

    assert (
        grammar_locator_carry(
            9,
            (0, 0),
            1,
            46,
            -6,
            2,
            compare,
            charge_work=_no_charge,
            charge_bits=_no_charge,
        )
        == 4
    )
    assert calls == [(2, False)]


def test_sparse_locator_uses_no_scale_at_astronomical_position() -> None:
    huge = 10**50
    reads: list[int] = []
    h, ell = rational_low_parts(
        1, -1, 9, huge, huge - 7, charge_work=_no_charge, charge_bits=reads.append
    )
    assert 0 <= h < 10 and ell == -1
    assert max(reads) < 100_000


def test_invalid_sparse_rational_fails_closed() -> None:
    with pytest.raises(ValueError, match="not integral"):
        rational_low_parts(
            2, 1, 7, 4, 2, charge_work=_no_charge, charge_bits=_no_charge
        )


def test_grammar_carry_rejects_non_boolean_remainder_authority() -> None:
    with pytest.raises(ValueError, match="non-boolean"):
        grammar_locator_carry(
            9,
            (0, 0),
            1,
            46,
            -6,
            2,
            lambda threshold, complement: 2,  # type: ignore[arg-type,return-value]
            charge_work=_no_charge,
            charge_bits=_no_charge,
        )
