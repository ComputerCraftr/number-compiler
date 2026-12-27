"""Observe an installed fixed-marker witness and reject a changed result."""

import contextlib
import io
import json
from collections.abc import Callable
from dataclasses import replace
from fractions import Fraction
from unittest.mock import patch

from number_compiler import NumberCompiler
from number_compiler.api.cli import main
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse.radix_window import RootSeed
from number_compiler.sequences.xor_rev8 import fixed_marker_band as module
from number_compiler.sequences.xor_rev8.fixed_marker_check import (
    FixedMarkerWitness,
    check_fixed_marker_witness,
)
from number_compiler.sequences.xor_rev8.periodic_source import periodic_value


def run() -> None:
    """Exercise the actual CLI dispatch and its installed checker boundary."""
    args = [
        "xor2rev8",
        "--seed",
        "8/7",
        "--nth",
        "2",
        "--spatial-band-start",
        "0",
        "--spatial-band-count",
        "3",
        "--format",
        "json",
    ]
    witnessed: list[FixedMarkerWitness] = []
    corrupt: str | None = None

    def observe(
        source: Fraction | RootSeed,
        multiplier: int,
        start: int,
        count: int,
        witness: FixedMarkerWitness,
        *,
        max_state_bits: int,
        max_tail_digits: int,
        charge: Callable[[int], None],
    ) -> None:
        if corrupt is not None:
            original = getattr(witness, corrupt)
            if corrupt == "incoming":
                altered = (original + 1) % multiplier
            else:
                altered = ((original[0] + 1) % 8, *original[1:])
            witness = replace(witness, **{corrupt: altered})
        check_fixed_marker_witness(
            source,
            multiplier,
            start,
            count,
            witness,
            max_state_bits=max_state_bits,
            max_tail_digits=max_tail_digits,
            charge=charge,
        )
        witnessed.append(witness)

    with patch.object(module, "check_fixed_marker_witness", observe):
        buffer = io.StringIO()
        with contextlib.redirect_stdout(buffer):
            assert main(args, shared_cache=False) == 0
        result = json.loads(buffer.getvalue())
        expected = FixedMarkerWitness(
            (1,),
            (1, 1, 1),
            (2, 2, 2, 2),
            (2,),
            ((1, 2), (1, 2), (3, 3)),
            (5, 5, 5),
            0,
        )
        assert witnessed == [expected]
        band = result["info"]["spatial.digit-band"]
        assert (band["start"], band["digits"]) == (0, [5, 5, 5])
        for field in (
            "output",
            "whole_lsd",
            "fraction_msd",
            "first_product_lsd",
            "incoming",
        ):
            corrupt = field
            with (
                contextlib.redirect_stdout(io.StringIO()),
                contextlib.redirect_stderr(io.StringIO()),
            ):
                assert main(args, shared_cache=False) == 2
            assert witnessed == [expected]
    # Independent fixed 128-octal-digit references cover both sides of the
    # marker. The second element in each pair is the reflected source sheet.
    corrupt = None
    fixtures = (
        ("xor2rev8", "8/7", -4, ((1, 2), (1, 2), (1, 2), (1, 2), (3, 3), (2, 1))),
        ("xor2rev8", "8/7", 3, ((2, 1),) * 6),
        ("xor3rev8", "8/7", -4, ((1, 3), (1, 3), (1, 3), (1, 3), (2, 2), (3, 1))),
        ("xor3rev8", "8/7", 3, ((3, 1),) * 6),
        ("xor2rev8", "sqrt(2)", -4, ((0, 1), (4, 0), (2, 4), (3, 6), (3, 3), (6, 3))),
        ("xor2rev8", "sqrt(2)", 3, ((0, 4), (1, 0), (0, 4), (7, 7), (1, 4), (5, 6))),
        ("xor3rev8", "sqrt(2)", -4, ((0, 1), (4, 4), (2, 7), (3, 1), (2, 2), (1, 3))),
        ("xor3rev8", "sqrt(2)", 3, ((4, 4), (1, 0), (4, 4), (6, 7), (6, 4), (3, 6))),
    )
    with patch.object(module, "check_fixed_marker_witness", observe):
        for family, seed, start, pairs in fixtures:
            witnessed.clear()
            buffer = io.StringIO()
            with contextlib.redirect_stdout(buffer):
                assert (
                    main(
                        [
                            family,
                            "--seed",
                            seed,
                            "--nth",
                            "2",
                            "--spatial-band-start",
                            str(-(start + 5)),
                            "--spatial-band-count",
                            "6",
                            "--format",
                            "json",
                        ],
                        shared_cache=False,
                    )
                    == 0
                )
            packet = json.loads(buffer.getvalue())
            assert len(witnessed) == 1 and witnessed[0].band_pairs == pairs
            band = packet["info"]["spatial.digit-band"]
            assert band["start"] == -(start + 5)
            assert band["digits"] == list(reversed(witnessed[0].output))
    # Exact API continuation is checked against the existing public two-step
    # CLI observation without changing the latter's finite-oracle contract.
    for family, rational_seed, multiplier, next_value in (
        ("xor2rev8", Fraction(1, 7), 2, Fraction(5, 7)),
        ("xor3rev8", Fraction(1, 7), 3, Fraction(52, 7)),
        ("xor2rev8", Fraction(2, 3), 2, Fraction(0)),
        ("xor2rev8", Fraction(5, 7), 2, Fraction(5, 28)),
        ("xor2rev8", Fraction(40, 7), 2, Fraction(10, 7)),
    ):
        value = NumberCompiler(shared_cache=False).xor_real(rational_seed, multiplier)
        assert value.next_rational() == next_value
        buffer = io.StringIO()
        with contextlib.redirect_stdout(buffer):
            assert (
                main(
                    [
                        family,
                        "--seed",
                        str(rational_seed),
                        "--nth",
                        "2",
                        "--format",
                        "json",
                    ],
                    shared_cache=False,
                )
                == 0
            )
        observed = json.loads(buffer.getvalue())
        whole, remainder = divmod(next_value.numerator, next_value.denominator)
        fraction_digits: list[str] = []
        for _ in range(24):
            digit, remainder = divmod(8 * remainder, next_value.denominator)
            fraction_digits.append(str(digit))
        assert observed["scope"] == "two_step_octal_real_digit_oracle"
        assert observed["integer_component"] == str(whole)
        assert observed["fractional_octal"] == "".join(fraction_digits)
    # These pairs have independently checked CLI fractional expansions above.
    compiler = NumberCompiler(shared_cache=False)
    for source, expected_return in (
        (Fraction(1, 7), Fraction(5, 28)),
        (Fraction(8, 7), Fraction(10, 7)),
    ):
        assert (
            compiler.xor_real(source, 2, max_steps=4).advance_rational(2)
            == expected_return
        )
    for source, multiplier, reason in (
        (Fraction(1, 7), 3, "changed the fixed marker"),
        (Fraction(2, 3), 2, "integer endpoint"),
    ):
        try:
            compiler.xor_real(source, multiplier, max_steps=4).advance_rational(2)
        except ValueError as error:
            assert reason in str(error)
        else:
            raise AssertionError("unsafe periodic composition was accepted")
    try:
        compiler.xor_real(Fraction(1, 7), 2, max_steps=4, max_work=1).advance_rational(
            2
        )
    except BudgetExhausted:
        pass
    else:
        raise AssertionError("unfunded periodic composition was accepted")
    assert periodic_value((7, 7), 0) == 1
    try:
        NumberCompiler(shared_cache=False).xor_real(Fraction(1, 3), 3).next_rational()
    except ValueError as error:
        assert "two-sided phase" in str(error) or "ambiguous" in str(error)
    else:
        raise AssertionError("ambiguous lower tail was accepted")
    try:
        NumberCompiler(shared_cache=False).xor_real(
            Fraction(1, 7), 2, max_work=1
        ).next_rational()
    except BudgetExhausted:
        pass
    else:
        raise AssertionError("unfunded periodic continuation was accepted")
    print(json.dumps({"checked_witness": True, "tamper_rejected": True}))


if __name__ == "__main__":
    run()
