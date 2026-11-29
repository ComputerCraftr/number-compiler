"""Check a fresh installed source-owned C0 point and its independent oracle."""

from __future__ import annotations

import json
import sys
from contextlib import redirect_stderr, redirect_stdout
from dataclasses import asdict
from importlib.metadata import distribution
from io import StringIO
from unittest.mock import patch

from number_compiler.api.cli_context import QueryContext
from number_compiler.api.cli_requests import parse_request
from number_compiler.api.number_api import NumberCompiler
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.double_reverse import c0_pointed_aperture
from number_compiler.sequences.double_reverse.power import DoubleReverseTerm


def main(expect_native: bool) -> None:
    (entry,) = distribution("number-compiler").entry_points.select(
        group="console_scripts", name="number-compiler"
    )
    run = entry.load()
    route = c0_pointed_aperture.c0_pointed_aperture
    observed: list[c0_pointed_aperture.C0PointedAperture] = []
    seed = 1
    args = [
        "2rev10",
        "--seed",
        str(seed),
        "--no-value",
        "--info",
        "spatial.stencil",
        "--format",
        "json",
    ]

    def observe(
        seed: int,
        generation: int,
        position: int,
        *,
        max_steps: int,
        max_state_bits: int,
        ledger: ResourceLedger,
    ) -> c0_pointed_aperture.C0PointedAperture | None:
        point = route(
            seed,
            generation,
            position,
            max_steps=max_steps,
            max_state_bits=max_state_bits,
            ledger=ledger,
        )
        if point is not None:
            observed.append(point)
        return point

    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("point query opened the full term")

    # Digit extraction from the complete literal row is independent of the
    # clipped gate and the receiving response bank. Avoid process decimal
    # limit changes by reversing and multiplying decimal bytes directly.
    wanted = {}
    row = b"1"
    for tick in range(9970):
        if tick in (9967, 9969):
            wanted[tick] = (row[414] - 48, len(row))
        carry = 0
        digits = bytearray()
        for digit in reversed(row):
            carry, emitted = divmod(2 * (digit - 48) + carry, 10)
            digits.append(48 + emitted)
        if carry:
            digits.append(48 + carry)
        row = bytes(digits).rstrip(b"0")

    for tick in (9967, 9969):
        with (
            patch.object(DoubleReverseTerm, "__init__", forbidden),
            patch.object(c0_pointed_aperture, "c0_pointed_aperture", observe),
            redirect_stdout(StringIO()) as output,
        ):
            assert (
                run(
                    [
                        *args,
                        "--nth",
                        str(tick),
                        "--max-state-bits",
                        "16384",
                        "--spatial-stencil-position",
                        "414",
                    ]
                )
                == 0
            )
        packet = json.loads(output.getvalue())["info"]["spatial.stencil"]
        assert (packet["digit"], packet["width"]) == wanted[tick]
    first, second = observed
    assert first.native == second.native == expect_native
    assert (first.prefix_steps, first.literal_cells, first.clipped_cells) == (
        3875,
        3752939,
        3579744,
    )
    assert second.prefix_steps == 3875 and second.clipped_cells > first.clipped_cells

    compiler = NumberCompiler(max_cached_terms=4)
    owners: list[c0_pointed_aperture.C0PointedOwner] = []
    original_acquire = c0_pointed_aperture.C0PointedOwner.acquire

    def trace_owner(
        owner: c0_pointed_aperture.C0PointedOwner,
        demand: c0_pointed_aperture.C0PointedDemand,
    ) -> c0_pointed_aperture.C0PointedAperture | None:
        owners.append(owner)
        return original_acquire(owner, demand)

    for source, tick, expected in ((1, 9967, 6), (1, 9969, 4), (4, 9967, 4)):
        request = parse_request(
            [
                "2rev10",
                "--seed",
                str(source),
                "--nth",
                str(tick),
                "--no-value",
                "--info",
                "spatial.stencil",
                "--spatial-stencil-position",
                "414",
                "--max-state-bits",
                "16384",
                "--format",
                "json",
            ]
        )
        assert request is not None
        with patch.object(c0_pointed_aperture.C0PointedOwner, "acquire", trace_owner):
            for _ in range(2):
                with QueryContext(request, compiler) as context:
                    packet = context.information()["spatial.stencil"]
                    assert packet["digit"] == expected
        assert owners[-1] is owners[-2]
        assert owners[-1].ledger.counters["double_reverse_c0_point_acquisitions"] == 1
        assert owners[-1].ledger.counters["double_reverse_c0_point_publications"] == 1
        assert owners[-1].ledger.counters["double_reverse_c0_point_cache_hits"] == 1
    assert len({id(owner) for owner in owners}) == 3
    compiler.clear_powered_cache()
    for position, options in (
        ("414", ()),
        ("414", ("--max-state-bits", "15495")),
        ("414", ("--max-state-bits", "16384", "--max-steps", "3874")),
        ("415", ("--max-state-bits", "16384")),
    ):
        with redirect_stderr(StringIO()) as errors:
            assert (
                run(
                    [
                        *args,
                        "--nth",
                        "9967",
                        "--spatial-stencil-position",
                        position,
                        *options,
                    ]
                )
                == 2
            )
        assert "step budget" in errors.getvalue()

    ledger = ResourceLedger(max_nodes=1024)
    with patch.object(c0_pointed_aperture, "_native", forbidden):
        try:
            route(seed, 9967, 414, max_steps=4096, max_state_bits=16384, ledger=ledger)
        except BlockContextBudgetExceeded as error:
            assert "node" in str(error)
        else:
            raise AssertionError("tight scratch admitted a physical aperture")
    assert ledger.nodes == ledger.entries == 0
    print(json.dumps([asdict(point) for point in observed]))


if __name__ == "__main__":
    main(sys.argv[1] == "native")
