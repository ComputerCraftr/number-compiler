"""Exercise the installed public owner or console entry without printing the seed."""

import argparse
import contextlib
import hashlib
import importlib.metadata
import io
import json
import os
import sys
import time
from pathlib import Path
from types import FrameType
from typing import cast

import number_compiler
from number_compiler import DoubleReverseTermQuery, FiveReverseTermQuery, NumberCompiler
from number_compiler.api.reverse_payloads import (
    DoubleReverseTermPayload,
    FiveReverseTermPayload,
)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--multiplier", type=int, choices=(2, 5), required=True)
    parser.add_argument(
        "--case",
        choices=("short", "route", "nonreturn", "long", "fringe-left", "fringe-right"),
        required=True,
    )
    parser.add_argument("--cache", choices=("fresh", "polluted"), required=True)
    parser.add_argument("--surface", choices=("owner", "cli"), required=True)
    parser.add_argument(
        "--enabled", choices=("0", "1", "default", "off-default"), required=True
    )
    parser.add_argument("--trace", action="store_true")
    parser.add_argument("--require-plan", action="store_true")
    parser.add_argument("--expected-sha256", required=True)
    args = parser.parse_args()
    if args.require_plan and (args.surface != "owner" or not args.trace):
        raise ValueError("plan qualification requires a traced installed owner")
    if (
        not Path(number_compiler.__file__)
        .resolve(strict=True)
        .is_relative_to(Path(sys.prefix).resolve(strict=True))
    ):
        raise ValueError("package is not installed in the active environment")
    for key in (
        "NUMBER_COMPILER_ENABLE_PERIODIC_NATIVE",
        "NUMBER_COMPILER_ENABLE_PERIODIC_NATIVE_X5",
        "NUMBER_COMPILER_ENABLE_NATIVE_REVERSE",
        "NUMBER_COMPILER_ENABLE_5REV10_NATIVE",
        "NUMBER_COMPILER_EXPERIMENTAL_PERIODIC_ROTOR",
    ):
        os.environ.pop(key, None)
    if args.enabled in ("0", "1"):
        os.environ["NUMBER_COMPILER_ENABLE_PERIODIC_NATIVE"] = args.enabled
        os.environ["NUMBER_COMPILER_ENABLE_PERIODIC_NATIVE_X5"] = args.enabled
        os.environ["NUMBER_COMPILER_ENABLE_NATIVE_REVERSE"] = "1"
    elif args.enabled == "off-default":
        os.environ["NUMBER_COMPILER_ENABLE_PERIODIC_NATIVE"] = "0"
    sys.set_int_max_str_digits(0)
    start = time.perf_counter()
    if args.case in ("fringe-left", "fringe-right"):
        if args.multiplier != 5:
            raise ValueError("fringe source controls require five-reverse")
        first, last = ("41", "70") if args.case == "fringe-left" else ("48", "71")
        seed = int(first + "5148" * 200 + last)
        ticks, state_cap = 257, 4096
    else:
        denominator = 73 if args.case == "nonreturn" else 137
        repeats = 64 if args.case in ("short", "route") else 16385
        ticks = {"short": 128, "route": 257}.get(args.case, 2049)
        unit = (10**8 - 1) // denominator
        seed = unit * ((10 ** (8 * repeats) - 1) // (10**8 - 1))
        state_cap = 500_000
    acquisition = time.perf_counter() - start
    query_type = (
        DoubleReverseTermQuery if args.multiplier == 2 else FiveReverseTermQuery
    )
    calls = 0
    ffi = {"batch": 0, "edges": 0}
    source_edges: dict[str, object] = {}

    def profile(frame: FrameType, event: str, arg: object) -> None:
        nonlocal calls
        if event == "c_call":
            name = getattr(arg, "__name__", "")
            if name == "periodic_h_batch":
                ffi["batch"] += 1
            elif name == "periodic_h_edges":
                ffi["edges"] += 1
        if (
            event == "return"
            and frame.f_code.co_name == "_admit_padded_h_inlet"
            and type(arg) is tuple
        ):
            fields = cast(tuple[object, ...], arg)
            if len(fields) == 2:
                cells, horizon = fields
                if type(cells) is tuple and type(horizon) is int:
                    values = cast(tuple[object, ...], cells)
                    if len(values) >= 2:
                        source_edges.update(
                            first=list(values[:2]),
                            last=list(values[-2:]),
                            horizon=horizon,
                        )
        if (
            event == "call"
            and frame.f_code.co_name == "advance_ring"
            and frame.f_code.co_filename.endswith(
                "/arithmetic/carry/reflected_h_periodic.py"
            )
            and "periodic_kernels" in frame.f_code.co_qualname
        ):
            calls += 1

    pollution = 0.0
    warm = None
    counters = {}
    if args.surface == "owner":
        compiler = NumberCompiler(shared_cache=False)
        start = time.perf_counter()
        if args.cache == "polluted":
            for index in range(8):
                compiler.project(query_type(32, seed=100 + index)).materialize(
                    max_bits=4096
                )
            if compiler.powered_cache_info()["retained_terms"] != 8:
                raise ValueError("foreign owners were not retained")
        pollution = time.perf_counter() - start
        query = query_type(ticks, seed=seed, max_state_bits=state_cap)
        start = time.perf_counter()
        if args.trace:
            sys.setprofile(profile)
        try:
            term = compiler.project(query)
            endpoint = term.materialize(max_bits=state_cap)
        finally:
            sys.setprofile(None)
        elapsed = time.perf_counter() - start
        payload = term.payload
        if not isinstance(payload, (DoubleReverseTermPayload, FiveReverseTermPayload)):
            raise ValueError("unexpected installed reversal owner")
        counters = dict(payload.term.resource_ledger.counters)
        if args.require_plan and not calls:
            raise ValueError("qualified native route was not executed")
        if args.trace and calls:
            if (
                counters.get("reflected_h_periodic_plan_preparations") != 1
                or counters.get("reflected_h_periodic_plan_reuses") != 1
            ):
                raise ValueError(
                    "native query did not reuse its admitted physical plan"
                )
        start = time.perf_counter()
        if term.materialize(max_bits=state_cap) != endpoint:
            raise ValueError("warm owner differs")
        warm = time.perf_counter() - start
        text = str(endpoint)
        payload.term.dispose()
        compiler.clear_powered_cache()
    else:
        if args.cache != "fresh":
            raise ValueError("CLI fixture requires a fresh process")
        (entry,) = importlib.metadata.distribution(
            "number-compiler"
        ).entry_points.select(group="console_scripts", name="number-compiler")
        output = io.StringIO()
        start = time.perf_counter()
        if args.trace:
            sys.setprofile(profile)
        try:
            with contextlib.redirect_stdout(output):
                status = entry.load()(
                    [
                        f"{args.multiplier}rev10",
                        "--seed",
                        str(seed),
                        "--nth",
                        str(ticks),
                        "--max-state-bits",
                        str(state_cap),
                        "--format",
                        "json",
                    ]
                )
        finally:
            sys.setprofile(None)
        elapsed = time.perf_counter() - start
        if status != 0:
            raise ValueError("installed CLI refused the request")
        text = str(json.loads(output.getvalue())["value"])
    digest = hashlib.sha256(text.encode("ascii")).hexdigest()
    if digest != args.expected_sha256:
        raise ValueError("endpoint differs from independent literal oracle")
    print(
        json.dumps(
            {
                "surface": args.surface,
                "case": args.case,
                "cache": args.cache,
                "multiplier": args.multiplier,
                "enabled": args.enabled,
                "sha256": digest,
                "native_calls": calls,
                "native_ffi": ffi,
                "source_edges": source_edges,
                "counters": counters,
                "acquisition_seconds": acquisition,
                "pollution_seconds": pollution,
                "cold_seconds": elapsed,
                "warm_seconds": warm,
                "timing_instrumented": args.trace,
            },
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
