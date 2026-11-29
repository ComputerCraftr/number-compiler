"""Installed public Collatz execution and legacy package retirement checks."""

from __future__ import annotations

import json
import sys
from contextlib import redirect_stdout
from importlib.resources import files
from importlib.util import find_spec
from io import StringIO
from pathlib import Path

import number_compiler as api
from number_compiler.api.cli import main

_RETIRED_MODULES = (
    "hashlife.execution.continuations.diamond_runtime",
    "hashlife.execution.continuations.diamond_dependencies",
    "hashlife.execution.continuations.generic_higher",
    "hashlife.execution.diamond_payload",
    "hashlife.observation.diamond_query",
    "hashlife.observation.diamond_parametric_query",
    "hashlife.interfaces.semantic_reachable_profile",
    "sequences.collatz.diamond_cycle",
    "sequences.collatz.physical_kernel",
    "sequences.collatz.physical_pair_certificate",
)


def _check_point_cache() -> None:
    term = api.PoweredCollatzTerm(27, 16, shared_cache=False)
    expected = 121
    points = (0, 2)
    digits = tuple(expected >> point & 1 for point in points)
    assert tuple(term.digit(point) for point in points) == digits
    before = dict(term.resource_ledger.counters)
    assert before["source_image_publications"] > 0
    term.resource_ledger.evict_query_memos()
    assert tuple(term.digit(point) for point in reversed(points)) == digits[::-1]
    after = term.resource_ledger.counters
    assert after["microblock_hits"] >= before.get("microblock_hits", 0) + 2
    for key in ("source_image_publications", "output_morphism_visits"):
        assert after.get(key, 0) == before.get(key, 0)
    assert term.materialize(max_bits=16) == expected


def _check_moving_cut() -> None:
    arguments = [
        "collatz",
        "--seed",
        "27",
        "--nth",
        "17",
        "--no-value",
        "--info",
        "temporal.diagonal-carry",
        "--format",
        "json",
    ]
    with redirect_stdout(StringIO()) as full:
        assert main(arguments) == 0
    with redirect_stdout(StringIO()) as clipped:
        assert main([*arguments, "--temporal-clock-max-digits", "2"]) == 0
    key = "temporal.diagonal-carry"
    complete = json.loads(full.getvalue())["info"][key]
    prefix = json.loads(clipped.getvalue())["info"][key]
    assert prefix["physical_endpoint"] == complete["physical_endpoint"] == 364
    assert prefix["field"]["digits"] == complete["field"]["digits"][:2]
    assert complete["complete"] is True and prefix["complete"] is False


def check() -> None:
    for module in _RETIRED_MODULES:
        assert find_spec(f"number_compiler.{module}") is None, module
    for artifact in ("physical_collatz_four.zlib", "physical_collatz_eight_left.zlib"):
        assert not files("number_compiler").joinpath("kernels", artifact).is_file()
    assert api.__file__ is not None
    assert Path(sys.prefix).resolve() in Path(api.__file__).resolve().parents
    _check_point_cache()
    _check_moving_cut()
    assert (
        api.PoweredCollatzTerm(7, 4, shared_cache=False).materialize(max_bits=16) == 17
    )
    try:
        api.PoweredCollatzTerm(27, 16, max_context_nodes=0).digit(0)
    except api.BlockContextBudgetExceeded:
        pass
    else:
        raise AssertionError("zero context budget admitted a Collatz point")


if __name__ == "__main__":
    check()
