"""Check installed CLI source identity and shared producer/checker work budget."""

import contextlib
import io
import json
from collections.abc import Callable
from fractions import Fraction
from typing import cast
from unittest.mock import patch

from number_compiler.api.cli import main
from number_compiler.sequences.double_reverse.radix_window import RootSeed
from number_compiler.sequences.xor_rev8 import fixed_marker_band as owner
from number_compiler.sequences.xor_rev8.fixed_marker_check import (
    FixedMarkerWitness,
    check_fixed_marker_witness,
)


def check_case(family: str, seed: str, expected_source: Fraction | RootSeed) -> None:
    """Find the exact deterministic budget boundary on the real installed route."""
    entered: list[Fraction | RootSeed] = []
    charges: list[int] = []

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
        entered.append(source)

        def observed_charge(units: int) -> None:
            charges.append(units)
            charge(units)

        check_fixed_marker_witness(
            source,
            multiplier,
            start,
            count,
            witness,
            max_state_bits=max_state_bits,
            max_tail_digits=max_tail_digits,
            charge=observed_charge,
        )

    def execute(limit: int) -> tuple[int, dict[str, object]]:
        entered.clear()
        charges.clear()
        out = io.StringIO()
        args = [
            family,
            "--seed",
            seed,
            "--nth",
            "2",
            "--spatial-band-start=0",
            "--spatial-band-count",
            "3",
            "--format",
            "json",
            "--xor-max-cut-work",
            str(limit),
        ]
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()):
            result = main(args, shared_cache=False)
        return result, json.loads(out.getvalue())

    with patch.object(owner, "check_fixed_marker_witness", observe):
        upper = 1
        while execute(upper)[0] != 0:
            upper *= 2
            assert upper <= 1_000_000
        lower = 0
        while lower + 1 < upper:
            middle = (lower + upper) // 2
            if execute(middle)[0] == 0:
                upper = middle
            else:
                lower = middle
        status, packet = execute(upper)
        assert status == 0 and entered == [expected_source]
        assert charges and all(type(n) is int and n >= 0 for n in charges)
        info = packet["info"]
        assert isinstance(info, dict)
        band = cast(dict[str, object], info)["spatial.digit-band"]
        assert isinstance(band, dict)
        digits = cast(dict[str, object], band)["digits"]
        assert isinstance(digits, list)
        assert band["start"] == 0 and len(cast(list[object], digits)) == 3
        status, packet = execute(upper - 1)
        assert status == 2 and packet["status"] == "budget_exhausted"
        assert entered == [expected_source] and charges
        assert "digits" not in packet


def run() -> None:
    check_case("xor2rev8", "8/7", Fraction(8, 7))
    check_case("xor3rev8", "sqrt(2)", RootSeed(2, Fraction(2)))
    print(json.dumps({"source_and_shared_budget": True}))


if __name__ == "__main__":
    run()
