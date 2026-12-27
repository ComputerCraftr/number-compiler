"""Independent q55 oracle for an installed fractional return readout."""

import json
import sys
from contextlib import redirect_stdout
from fractions import Fraction
from io import StringIO
from unittest.mock import patch

TICKS = 1_000_000
START = 10**12 + 11
COUNT = 24


def independent_digits() -> tuple[int, ...]:
    """Find the actual residue/width cycle with literal bounded arithmetic."""
    denominator = (1 << 20) - 1
    value = 56 * (denominator // 55)
    seen: dict[tuple[int, int], int] = {}
    residues: list[int] = []
    while True:
        whole, residue = divmod(value, denominator)
        key = residue, whole.bit_length() % 20
        if key in seen:
            entry = seen[key]
            break
        seen[key] = len(residues)
        residues.append(residue)
        reflected = int(f"{residue:020b}"[::-1], 2)
        value += reflected << whole.bit_length()
    period = len(residues) - entry
    assert (entry, period) == (51, 32)
    remainder = residues[entry + (TICKS - entry) % period]
    remainder = remainder * pow(2, START - 1, denominator) % denominator
    digits: list[int] = []
    for _ in range(COUNT):
        digit, remainder = divmod(2 * remainder, denominator)
        digits.append(digit)
    return tuple(digits)


def arguments() -> list[str]:
    return [
        "reverse-add",
        "--base",
        "2",
        "--seed",
        "56/55",
        "--nth",
        str(TICKS),
        "--max-steps",
        str(TICKS),
        "--max-state-bits",
        str(TICKS),
        "--spatial-band-start",
        str(START),
        "--spatial-band-count",
        str(COUNT),
        "--no-value",
        "--format",
        "json",
    ]


def main() -> None:
    if sys.argv[1] not in ("native", "pure"):
        raise ValueError("expected installed native or pure mode")
    from number_compiler.api.cli import main as cli
    from number_compiler.arithmetic.fields import binary_contracting_return as owner

    original = owner.contracting_binary_fraction
    calls = 0

    def checked(
        source: Fraction, ticks: int, max_bits: int, *, discovery_limit: int = 4096
    ) -> Fraction | None:
        nonlocal calls
        calls += 1
        return original(source, ticks, max_bits, discovery_limit=discovery_limit)

    output = StringIO()
    with (
        patch.object(owner, "contracting_binary_fraction", side_effect=checked),
        patch.object(
            owner,
            "contracting_binary_endpoint",
            side_effect=AssertionError("whole endpoint"),
        ),
        patch(
            "number_compiler.sequences.double_reverse.rational._periodic_reverse_add_step",
            side_effect=AssertionError("scalar periodic fallback"),
        ),
        redirect_stdout(output),
    ):
        assert cli(arguments(), shared_cache=False) == 0
    packet = json.loads(output.getvalue())
    band = packet["info"]["spatial.digit-band"]
    assert calls == 1 and packet["value"] is None
    assert band["start"] == START and band["digits"] == list(independent_digits())


if __name__ == "__main__":
    main()
