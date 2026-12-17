"""Exercise the bounded final quiet aperture through an installed CLI."""

from __future__ import annotations

import contextlib
import io
import json
import os
import sys
from typing import cast

from number_compiler.api.cli import main
from number_compiler.kernels import decimal_edge_kernel

mode, edge_host = sys.argv[1:]
assert (decimal_edge_kernel() is not None) == (mode == "native")
args = [
    "reverse-add",
    "--seed",
    "742428765391",
    "--nth",
    "1",
    "--no-value",
    "--info",
    "temporal.matrix",
    "--info",
    "metrics",
    "--temporal-matrix-kind",
    "source-transfer",
    "--temporal-matrix-steps",
    "4",
    "--temporal-matrix-pair-depth",
    "2",
    "--format",
    "json",
]


def run(enabled: bool, arguments: list[str]) -> tuple[int, str, str]:
    if enabled:
        os.environ["NUMBER_COMPILER_ENABLE_Q19_EDGE_CHECKPOINT"] = "1"
    else:
        os.environ.pop("NUMBER_COMPILER_ENABLE_Q19_EDGE_CHECKPOINT", None)
    with contextlib.redirect_stdout(io.StringIO()) as output:
        with contextlib.redirect_stderr(io.StringIO()) as error:
            status = main(arguments, shared_cache=False)
    return status, output.getvalue(), error.getvalue()


status, output, error = run(False, args)
assert status == 2 and not output and "no certified K-digit carry phase" in error
status, output, error = run(True, args)
if mode == "pure" or edge_host == "unsupported":
    assert status == 2 and not output and "no certified K-digit carry phase" in error
else:
    assert status == 0, error
    packet = cast(dict[str, object], json.loads(output))
    info = cast(dict[str, object], packet["info"])
    matrix = cast(dict[str, object], info["temporal.matrix"])
    assert matrix["source_width_growth"] == [1, 0, 1, 0]
    assert matrix["source_pair"] == [6, 5]
    assert [8, 8] in cast(list[list[int]], matrix["conditional_endpoint_pairs"])
    assert matrix["future_q19_roots_constructed"] is False
    metrics = cast(dict[str, object], info["metrics"])
    execution = cast(dict[str, object], metrics["execution_metrics"])
    observations = cast(dict[str, object], execution["observations"])
    counts = dict(cast(list[tuple[str, int]], observations["reverse_quotient_work"]))
    assert counts["q19_edge_source_reads"] == 12
    assert counts["q19_edge_native_calls"] == 4
    assert counts["q19_edge_cells"] == 30

# The existing output bit limit remains enforced on a value demand.
with_value = [argument for argument in args if argument != "--no-value"]
status, output, error = run(True, [*with_value, "--max-output-bits", "8"])
refusal = cast(dict[str, object], json.loads(output))
refusal_error = cast(dict[str, object], refusal["error"])
assert status == 2 and not error
assert refusal["status"] == "budget_exhausted"
assert "exceeds --max-output-bits" in str(refusal_error["message"])
