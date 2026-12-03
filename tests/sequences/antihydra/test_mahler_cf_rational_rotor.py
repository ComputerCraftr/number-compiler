"""Literal source controls for a bounded rational digit rotor."""

from __future__ import annotations

from math import gcd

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
                        matrix, matched_rows, packet = result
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
