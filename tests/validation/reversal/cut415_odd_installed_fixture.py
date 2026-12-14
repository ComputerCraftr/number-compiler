"""Exercise installed cut-415 reads while excluding endpoint execution."""

from __future__ import annotations

import json
import sys
from contextlib import ExitStack, redirect_stdout
from io import StringIO
from typing import Any
from unittest.mock import patch

from number_compiler.api import cli, number_api
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.double_reverse import (
    c0_pointed_aperture,
    joined_cut_source,
    packed_c0_aperture,
    reflected_boundary_return,
)
from number_compiler.sequences.double_reverse.power import DoubleReverseTerm
from number_compiler.sequences.double_reverse.temporal_hashlife import (
    DoubleReverseTemporalHashlife,
)


def _forbidden(*_args: object, **_kwargs: object) -> None:
    raise AssertionError("cut-415 read opened a forbidden execution path")


def _query(case: dict[str, Any]) -> None:
    output = StringIO()
    with redirect_stdout(output):
        assert (
            cli.main(
                [
                    "2rev10",
                    "--seed",
                    "1",
                    "--nth",
                    str(case["tick"]),
                    "--no-value",
                    "--info",
                    "spatial.digit-band",
                    "--spatial-band-start",
                    str(case["start"]),
                    "--spatial-band-count",
                    str(case["count"]),
                    "--format",
                    "json",
                ]
            )
            == 0
        )
    packet = json.loads(output.getvalue())
    band = packet["info"]["spatial.digit-band"]
    assert packet["value"] is None
    assert packet["index"] == case["tick"]
    assert (band["digits"], band["start"], band["count"], band["order"]) == (
        case["digits"],
        case["start"],
        case["count"],
        "units-first",
    )


def main() -> None:
    cases = json.loads(sys.argv[1])
    compiler = number_api.NumberCompiler(
        max_context_nodes=10000, max_cache_entries=20000
    )
    issue = packed_c0_aperture.issue_packed_c0_aperture
    join = joined_cut_source.joined_projection
    acquisitions = 0
    seam_controls = 0

    def capture(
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
        nonlocal acquisitions
        acquisitions += 1
        return issue(
            seed,
            generation,
            max_steps=max_steps,
            max_state_bits=max_state_bits,
            ledger=ledger,
            retained_cells=retained_cells,
            fused=fused,
            max_cells=max_cells,
        )

    def joined(
        tick: int, odd: joined_cut_source.RailRead, even: joined_cut_source.RailRead
    ) -> reflected_boundary_return.JoinedCutProjection:
        nonlocal seam_controls
        result = join(tick, odd, even)
        if seam_controls == 0:
            opposite = 5 if odd.current[0] < 5 else 0
            changed = bytes((opposite,)) + odd.current[1:]
            for altered_odd, altered_even in (
                (odd._replace(tick=tick + 2), even),
                (odd._replace(current=changed), even),
                (odd, even._replace(tick=tick + 3)),
                (
                    odd,
                    even._replace(
                        current=bytes((even.current[0] ^ 1,)) + even.current[1:]
                    ),
                ),
            ):
                try:
                    join(tick, altered_odd, altered_even)
                except ValueError:
                    pass
                else:
                    raise AssertionError("altered phase or carry seam was accepted")
            seam_controls += 1
        return result

    with ExitStack() as stack:
        stack.enter_context(
            patch.object(number_api, "NumberCompiler", return_value=compiler)
        )
        stack.enter_context(
            patch.object(DoubleReverseTerm, "prepare_endpoint", _forbidden)
        )
        stack.enter_context(
            patch.object(DoubleReverseTerm, "endpoint_root", _forbidden)
        )
        stack.enter_context(
            patch.object(DoubleReverseTemporalHashlife, "_cone_step", _forbidden)
        )
        stack.enter_context(
            patch.object(
                reflected_boundary_return, "prepare_joined_cut_415", _forbidden
            )
        )
        stack.enter_context(
            patch.object(
                reflected_boundary_return, "close_reflected_boundary", _forbidden
            )
        )
        for name in ("_portable", "_native", "_native_rail"):
            stack.enter_context(patch.object(c0_pointed_aperture, name, _forbidden))
        stack.enter_context(
            patch.object(packed_c0_aperture, "issue_packed_c0_aperture", capture)
        )
        stack.enter_context(
            patch.object(joined_cut_source, "joined_projection", joined)
        )
        stack.enter_context(patch("subprocess.Popen", _forbidden))
        # Entry and one certified 576-tick successor must share source issuance.
        for case in cases[:2]:
            _query(case)
        before = acquisitions
        for case in cases[2:4]:
            _query(case)
        assert acquisitions == before
        for case in cases[4:]:
            _query(case)
    assert seam_controls == 1
    print(json.dumps({"cases": len(cases), "source_acquisitions": acquisitions}))


if __name__ == "__main__":
    main()
