"""Exercise source-qualified Q19 edge receipts through an installed CLI."""

from __future__ import annotations

import json
import os
import platform
import sys
from contextlib import redirect_stdout
from io import StringIO
from typing import cast

from number_compiler.api.cli import main
from number_compiler.kernels import decimal_edge_kernel
from number_compiler.resources.process_cache import clear_process_cache

os.environ["NUMBER_COMPILER_ENABLE_Q19_EDGE_CHECKPOINT"] = "1"
seed = "1" * 700


def run(
    source: str, generation: int, shared: bool = True, *, status: int = 0
) -> dict[str, object]:
    with redirect_stdout(StringIO()) as output:
        code = main(
            [
                "reverse-add",
                "--seed",
                source,
                "--nth",
                str(generation),
                "--no-value",
                "--info",
                "temporal.macro",
                "--info",
                "metrics",
                "--format",
                "json",
            ],
            shared_cache=shared,
        )
    assert code == status
    return cast(dict[str, object], json.loads(output.getvalue()))


def compare(packet: dict[str, object], source: str, generation: int) -> dict[str, int]:
    value = int(source)
    for _ in range(generation):
        value += int(str(value)[::-1])
    expected = str(value)
    info = cast(dict[str, object], packet["info"])
    result = cast(dict[str, object], info["temporal.macro"])
    assert result == {
        "status": "available",
        "seed": int(source),
        "steps": generation,
        "target_width": len(expected),
        "prefix": expected[:2],
        "suffix": expected[-2:],
        "window_digits": 2,
        "boundary_states": 1,
        "relation_cache_hits": 0,
        "relation_cache_misses": 0,
        "relation_operations": 0,
        "reason": None,
        "full_integer_powered": False,
        "family": "reverse-add",
        "kind": "temporal.macro",
        "index": generation,
        "index_unit": "iterations",
    }
    metrics = cast(dict[str, object], info["metrics"])
    execution = cast(dict[str, object], metrics["execution_metrics"])
    observations = cast(dict[str, object], execution["observations"])
    return dict(cast(list[tuple[str, int]], observations["reverse_quotient_work"]))


clear_process_cache()
kernel = decimal_edge_kernel()
assert (kernel is not None) == (sys.argv[1] == "native")
if (
    kernel is None
    or sys.platform != "darwin"
    or platform.machine().lower() not in ("arm64", "aarch64")
):
    with_flag = cast(dict[str, object], run(seed, 64, status=3)["info"])
    os.environ["NUMBER_COMPILER_ENABLE_Q19_EDGE_CHECKPOINT"] = "0"
    without_flag = cast(dict[str, object], run(seed, 64, status=3)["info"])
    assert with_flag["temporal.macro"] == without_flag["temporal.macro"]
    sys.exit(0)
eq_high, eq_low, eq_width, _eq_work = kernel(
    bytes([4]) * 256, bytes([5]) * 256, 700, 64, 1, 764
)
assert eq_high is None and eq_low is None and eq_width == 0
first = compare(run(seed, 64), seed, 64)
second = compare(run(seed, 80), seed, 80)
repeat = compare(run(seed, 80), seed, 80)
independent = compare(run("2" + seed[1:], 80), "2" + seed[1:], 80)
bypass = compare(run(seed, 80, False), seed, 80)
assert first["q19_edge_reused_ticks"] == 0
assert 0 < first["q19_edge_cells"] <= 50_000
assert first["q19_edge_source_reads"] == 512
assert second["q19_edge_reused_ticks"] == 64
assert 0 < second["q19_edge_cells"] < first["q19_edge_cells"]
assert second.get("q19_edge_source_reads", 0) == 0
assert repeat["q19_edge_reused_ticks"] == 80
assert repeat.get("q19_edge_cells", 0) == 0
assert repeat.get("q19_edge_native_calls", 0) == 0
assert repeat.get("q19_edge_source_reads", 0) == 0
assert independent["q19_edge_reused_ticks"] == 0
assert independent["q19_edge_source_reads"] == 512
assert bypass["q19_edge_reused_ticks"] == 0
assert bypass["q19_edge_cells"] > second["q19_edge_cells"]
print(
    json.dumps({"first": first, "second": second, "repeat": repeat, "bypass": bypass})
)
