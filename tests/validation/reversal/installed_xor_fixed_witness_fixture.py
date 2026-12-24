"""Observe an installed fixed-marker witness and reject a changed result."""

import contextlib
import io
import json
from collections.abc import Callable
from dataclasses import replace
from fractions import Fraction
from unittest.mock import patch

from number_compiler.api.cli import main
from number_compiler.sequences.double_reverse.radix_window import RootSeed
from number_compiler.sequences.xor_rev8 import fixed_marker_band as module
from number_compiler.sequences.xor_rev8.fixed_marker_check import (
    FixedMarkerWitness,
    check_fixed_marker_witness,
)


def run() -> None:
    """Exercise the actual CLI dispatch and its installed checker boundary."""
    args = [
        "xor2rev8",
        "--seed",
        "8/7",
        "--nth",
        "2",
        "--xor-real-band-start",
        "-2",
        "--xor-real-band-count",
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
        assert (
            result["integer_width"],
            result["start_exponent"],
            result["digits"],
            result["carry_refinement_digits"],
        ) == (1, -2, [5, 5, 5], 1)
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
                            "--xor-real-band-start",
                            str(start),
                            "--xor-real-band-count",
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
            assert packet["digits"] == list(witnessed[0].output)
            assert packet["full_real_scalar_proved"] is False
    print(json.dumps({"checked_witness": True, "tamper_rejected": True}))


if __name__ == "__main__":
    run()
