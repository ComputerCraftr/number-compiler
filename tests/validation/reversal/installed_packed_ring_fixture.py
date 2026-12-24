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
        "--case", choices=("short", "route", "nonreturn", "long"), required=True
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
    denominator = 73 if args.case == "nonreturn" else 137
    repeats = 64 if args.case in ("short", "route") else 16385
    ticks = {"short": 128, "route": 257}.get(args.case, 2049)
    unit = (10**8 - 1) // denominator
    seed = unit * ((10 ** (8 * repeats) - 1) // (10**8 - 1))
    acquisition = time.perf_counter() - start
    query_type = (
        DoubleReverseTermQuery if args.multiplier == 2 else FiveReverseTermQuery
    )
    calls = 0

    def profile(frame: FrameType, event: str, arg: object) -> None:
        nonlocal calls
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
        query = query_type(ticks, seed=seed, max_state_bits=500_000)
        start = time.perf_counter()
        if args.trace:
            sys.setprofile(profile)
        try:
            term = compiler.project(query)
            endpoint = term.materialize(max_bits=500_000)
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
        if term.materialize(max_bits=500_000) != endpoint:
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
                        "500000",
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
