"""Literal source controls for a bounded rational digit rotor."""

from __future__ import annotations

from math import gcd

import pytest

from number_compiler.sequences.antihydra.mahler_cf_alternate_inlet import (
    alternate_inlet_product,
)
from number_compiler.sequences.antihydra.mahler_cf_dyadic_inlet import SettledPow5Inlet
from number_compiler.sequences.antihydra.mahler_cf_rational_rotor import (
    guarded_rotor_prefix,
)


def test_signed_threshold_finds_the_first_physical_exit() -> None:
    for exponent in range(4, 12):
        for denominator in (1, 3, 7, 9, 11, 13, 21, 33):
            assert gcd(denominator, 10) == 1
            for initial in range(denominator):
                for rows in range(1, 6):
                    for inner_width in (1, 2, 3):
                        source = [pow(5, exponent + t, 1000) for t in range(rows)]
                        reference = [
                            initial * pow(5, t, denominator) % denominator
                            for t in range(rows)
                        ]
                        matched_drive = all(
                            5 * source[t] // 1000 == 5 * reference[t] // denominator
                            for t in range(rows - 1)
                        )
                        result = guarded_rotor_prefix(
                            exponent,
                            4,
                            4,
                            rows,
                            25,
                            (initial, denominator, 3, inner_width, rows),
                        )
                        if not matched_drive:
                            assert result is None
                            continue
                        assert result is not None
                        matrix = result.matrix
                        matched_rows = result.matched_rows
                        packet = result.report
                        physical = [
                            value // (10 ** (3 - inner_width)) for value in source
                        ]
                        proposed = [
                            (10**inner_width * value) // denominator
                            for value in reference
                        ]
                        expected_exit = next(
                            (
                                i
                                for i, (a, b) in enumerate(
                                    zip(physical, proposed, strict=True)
                                )
                                if a != b
                            ),
                            rows,
                        )
                        assert matched_rows == packet["matched_rows"] == expected_exit
                        assert packet["first_exit_exponent"] == (
                            exponent + expected_exit if expected_exit < rows else None
                        )
                        a, b, c, d = 1, 0, 0, 1
                        for tick in range(expected_exit):
                            outer = pow(5, exponent + tick, 10000)
                            for digit in f"{outer:04d}":
                                coefficient = int(digit) + 1
                                a, b, c, d = (
                                    (a * coefficient + b) % 25,
                                    a,
                                    (c * coefficient + d) % 25,
                                    c,
                                )
                        assert matrix == (a, b, c, d)


def test_settled_source_alternate_cut_and_phase_are_physical() -> None:
    for cut in range(4, 19):
        for exponent in (cut, cut + 1, cut + 19, cut + 128):
            inlet = SettledPow5Inlet(exponent, cut)
            full = inlet.half_return_residue()
            assert full == pow(5, exponent, 10**cut)
            other = inlet.decimal_cut(cut, inlet.period // 2)
            assert other == pow(5, exponent + inlet.period // 2, 10**cut)
            assert (other - full) % 10**cut == 5 * 10 ** (cut - 1)
            for depth in range(1, cut + 1):
                assert inlet.decimal_cut(depth, 17) == pow(5, exponent + 17, 10**depth)


@pytest.mark.parametrize("modulus,wraps", ((5, 60), (25, 300)))
@pytest.mark.parametrize("offset", (-1, 0, 1))
@pytest.mark.parametrize("exponent", (4, 5, 6, 7))
def test_guarded_cut4_wrap_keeps_exact_ordered_endpoint(
    modulus: int, wraps: int, offset: int, exponent: int
) -> None:
    rows = 4 * wraps + offset
    phase_unit = 5**rows
    rotor = (phase_unit, 2 * phase_unit - 1, 1, 1, rows)
    issued = guarded_rotor_prefix(exponent, 4, 4, rows, modulus, rotor, use_return=True)
    assert issued is not None
    assert issued.matched_rows == rows
    assert issued.opened_rows == 0
    matrix = (1, 0, 0, 1)
    for step in range(rows):
        value = pow(5, exponent + step, 10000)
        for digit in f"{value:04d}":
            a, b, c, d = matrix
            coefficient = int(digit) + 1
            matrix = (
                (a * coefficient + b) % modulus,
                a,
                (c * coefficient + d) % modulus,
                c,
            )
    assert issued.matrix == matrix
    if offset == 0:
        assert issued.matrix_joins == 0


def test_guarded_cut4_other_modulus_keeps_the_ordered_return() -> None:
    rows, modulus = 240, 7
    phase_unit = 5**rows
    rotor = (phase_unit, 2 * phase_unit - 1, 1, 1, rows)
    issued = guarded_rotor_prefix(4, 4, 4, rows, modulus, rotor, use_return=True)
    assert issued is not None and issued.matched_rows == rows
    assert issued.matrix_joins > 0
    matrix = (1, 0, 0, 1)
    for step in range(rows):
        value = pow(5, 4 + step, 10000)
        for digit in f"{value:04d}":
            a, b, c, d = matrix
            coefficient = int(digit) + 1
            matrix = (
                (a * coefficient + b) % modulus,
                a,
                (c * coefficient + d) % modulus,
                c,
            )
    assert issued.matrix == matrix


def test_cut4_wrap_rejects_a_foreign_drive_before_return_dispatch(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    import number_compiler.sequences.antihydra.mahler_cf_relative_cut4 as cut4

    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("foreign drive reached the ordered return")

    monkeypatch.setattr(cut4, "cut4_action", forbidden)
    assert (
        guarded_rotor_prefix(4, 4, 4, 240, 5, (2, 13, 3, 1, 240), use_return=True)
        is None
    )


@pytest.mark.parametrize("width", (6, 8))
def test_rotor_joins_the_issued_half_return_before_the_exact_tail(width: int) -> None:
    cut, exponent, rows = 8, 9, 289
    phase = int(5 ** (rows - 2))
    proposed = (phase, 8 * phase + 1, 3, 1, rows)
    direct = guarded_rotor_prefix(exponent, cut, width, rows, 25, proposed)
    issued = guarded_rotor_prefix(
        exponent, cut, width, rows, 25, proposed, use_return=True
    )
    assert direct is not None and issued is not None
    assert issued.matrix == direct.matrix
    assert issued.report == direct.report
    assert issued.matched_rows == direct.matched_rows == 288
    assert issued.opened_rows == 32
    assert issued.matrix_joins > 0


@pytest.mark.parametrize("cut", (5, 6))
@pytest.mark.parametrize("modulus", (5, 25))
def test_alternate_inlet_keeps_order_at_every_physical_phase(
    cut: int, modulus: int
) -> None:
    period = 1 << (cut - 2)
    for phase in range(period):
        source = SettledPow5Inlet(cut + phase + 3 * period, cut)
        for width in (1, cut - 1, cut):
            rows = 12 * period + 3
            result = alternate_inlet_product(source, width, rows, modulus)
            assert result is not None
            a, b, c, d = 1, 0, 0, 1
            for index in range(rows):
                row = pow(5, source.exponent + index, int(10**cut))
                for digit in f"{row:0{cut}d}"[:width]:
                    coefficient = int(digit) + 1
                    a, b, c, d = (
                        (a * coefficient + b) % modulus,
                        a,
                        (c * coefficient + d) % modulus,
                        c,
                    )
            matrix, joins = result
            assert matrix == (a, b, c, d)
            assert 0 < joins < rows
