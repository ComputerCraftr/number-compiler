"""Installed CLI controls for source-owned suffix return reuse."""

from __future__ import annotations

import json
from contextlib import ExitStack, redirect_stdout
from dataclasses import replace
from io import StringIO
from time import perf_counter
from unittest.mock import patch

from number_compiler.api import cli, number_api
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_collection import collect_ledger_metrics
from number_compiler.resources.metric_keys import double_reverse as keys
from number_compiler.sequences.double_reverse import (
    c0_pointed_aperture,
    packed_c0_aperture,
    suffix_return_miter,
)
from number_compiler.sequences.double_reverse.power import DoubleReverseTerm


def arguments(generation: int) -> list[str]:
    return [
        "2rev10",
        "--seed",
        "1",
        "--nth",
        str(generation),
        "--no-value",
        "--info",
        "spatial.stencil",
        "--spatial-stencil-position",
        "414",
        "--format",
        "json",
    ]


def _forbidden(*_args: object, **_kwargs: object) -> None:
    raise AssertionError("the installed suffix point opened another execution path")


def _query(generation: int, width: int) -> float:
    start = perf_counter()
    with redirect_stdout(StringIO()) as output:
        assert cli.main(arguments(generation)) == 0
    elapsed = perf_counter() - start
    packet = json.loads(output.getvalue())
    assert packet["value"] is None and packet["index"] == generation
    point = packet["info"]["spatial.stencil"]
    assert point["status"] == "available"
    assert (point["digit"], point["width"], point["phase_out"]) == (6, width, 3)
    assert point["scope"] == "source-certified suffix point"
    return elapsed


def main() -> None:
    compiler = number_api.NumberCompiler(
        max_context_nodes=10000, max_cache_entries=20000
    )
    owners: list[c0_pointed_aperture.C0PointedOwner] = []
    acquire = c0_pointed_aperture.C0PointedOwner.acquire_packed
    apertures: list[packed_c0_aperture.PackedC0Aperture] = []
    issue = packed_c0_aperture.issue_packed_c0_aperture

    def capture(
        owner: c0_pointed_aperture.C0PointedOwner,
        demand: c0_pointed_aperture.C0PointedDemand,
    ) -> c0_pointed_aperture.C0PointedAperture | None:
        owners.append(owner)
        return acquire(owner, demand)

    def capture_aperture(
        seed: int,
        generation: int,
        *,
        max_steps: int,
        max_state_bits: int,
        ledger: ResourceLedger,
        retained_cells: int,
        fused: bool = False,
        max_cells: int = 8 * 1024 * 1024,
    ) -> packed_c0_aperture.PackedC0Aperture | None:
        assert retained_cells == 896
        aperture = issue(
            seed,
            generation,
            max_steps=max_steps,
            max_state_bits=max_state_bits,
            ledger=ledger,
            retained_cells=retained_cells,
            fused=fused,
            max_cells=max_cells,
        )
        if aperture is not None:
            apertures.append(aperture)
        return aperture

    with ExitStack() as stack:
        stack.enter_context(
            patch.object(
                packed_c0_aperture, "issue_packed_c0_aperture", capture_aperture
            )
        )
        stack.enter_context(
            patch.object(number_api, "NumberCompiler", return_value=compiler)
        )
        stack.enter_context(
            patch.object(c0_pointed_aperture.C0PointedOwner, "acquire_packed", capture)
        )
        stack.enter_context(patch.object(DoubleReverseTerm, "__init__", _forbidden))
        for path in ("_portable", "_native", "_native_rail"):
            stack.enter_context(patch.object(c0_pointed_aperture, path, _forbidden))
        cold = _query(9967, 4983)
        (owner,) = owners
        ledger = owner.ledger
        before = ledger.snapshot()
        assert before.counters[keys.DOUBLE_REVERSE_C0_PACKED_PHYSICAL_SPAN] == 9967
        assert before.counters[keys.DOUBLE_REVERSE_C0_PACKED_FULL_PREFIX] == 1789
        assert before.counters[keys.DOUBLE_REVERSE_C0_PACKED_QUARTETS] == 2489
        assert before.counters[keys.DOUBLE_REVERSE_C0_PACKED_QUIET_PAIRS] == 1
        assert (
            before.counters[keys.DOUBLE_REVERSE_C0_PACKED_CELL_EVALUATIONS] == 4061774
        )
        assert before.counters[keys.DOUBLE_REVERSE_C0_PACKED_PEAK_LIVE_BITS] == 3904
        assert before.counters[keys.DOUBLE_REVERSE_C0_SUFFIX_RETURN_EDGES] == 2338
        assert before.counters[keys.DOUBLE_REVERSE_C0_SUFFIX_RETURNS_ISSUED] == 1
        assert before.counters[keys.DOUBLE_REVERSE_C0_POINT_PUBLICATIONS] == 1
        assert before.entries == 1 and 512 <= before.peak_nodes <= 10000
        report = collect_ledger_metrics(ledger)
        assert (
            report.resource_audit_complete == 1
            and report.forbidden_future_payloads == 0
        )
        before = ledger.snapshot()

        stack.enter_context(
            patch.object(packed_c0_aperture, "issue_packed_c0_aperture", _forbidden)
        )
        stack.enter_context(
            patch.object(suffix_return_miter, "check_suffix_return", _forbidden)
        )
        stack.enter_context(patch("subprocess.Popen", _forbidden))
        warm_ticks = ((10543, 5271), (11119, 5559), (11695, 5847))
        warm = [_query(tick, width) for tick, width in warm_ticks]
        assert len(owners) == 4 and all(item is owner for item in owners)
        after = ledger.snapshot()

        delta = {
            name: value - before.counters.get(name, 0)
            for name, value in after.counters.items()
            if value != before.counters.get(name, 0)
        }
        assert delta == {
            keys.DOUBLE_REVERSE_C0_POINT_CACHE_HITS: 3,
            keys.DOUBLE_REVERSE_C0_SUFFIX_RETURN_HITS: 3,
            keys.DOUBLE_REVERSE_C0_SUFFIX_TRANSPORTED_TICKS: 576 * (1 + 2 + 3),
        }, delta
        assert (after.entries, after.nodes, after.peak_nodes) == (
            before.entries,
            before.nodes,
            before.peak_nodes,
        )

        selected = replace(owner.demand, position=414)
        for rejected in (
            replace(selected, seed=168),
            replace(selected, position=5847 - 415),  # The opposite end.
            replace(selected, position=417),
            replace(selected, generation=9969),  # The other pair phase.
            replace(selected, generation=9391),  # A congruent tick before entry.
            replace(selected, generation=9729),
            replace(selected, generation=11457),
            replace(selected, max_steps=1788),
            replace(selected, max_state_bits=3903),
        ):
            assert acquire(owner, rejected) is None
        assert ledger.snapshot() == after

        (aperture,) = apertures
        object.__setattr__(aperture, "phase", 1)
        try:
            acquire(owner, replace(selected, generation=11695))
        except ValueError as error:
            assert "stale or altered" in str(error)
        else:
            raise AssertionError("the installed owner accepted a mutated chart")

    print(
        json.dumps(
            {
                "cold_seconds": cold,
                "warm_seconds": warm,
                "charged_cells": report.resource_work_counters[
                    keys.DOUBLE_REVERSE_C0_PACKED_CHARGED_CELLS
                ],
                "miter_cells": before.counters[
                    keys.DOUBLE_REVERSE_C0_SUFFIX_RETURN_CELLS
                ],
                "peak_ledger_entries": before.peak_entries,
                "peak_ledger_nodes": before.peak_nodes,
            }
        )
    )


if __name__ == "__main__":
    main()
