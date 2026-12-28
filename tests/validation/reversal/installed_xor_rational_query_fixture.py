"""Compare the installed XOR rational query and its actual console route."""

import argparse
import json
import os
import runpy
import statistics
import subprocess
import sys
import time
from collections.abc import Callable
from fractions import Fraction
from functools import partial
from math import isqrt
from pathlib import Path
from types import FrameType, ModuleType
from typing import cast

import number_compiler
from number_compiler import NumberCompiler, kernels
from number_compiler.kernels import octal_word_module
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse.radix_window import RootSeed

_FLAG = "NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY"
_ROOT_FLAG = "NUMBER_COMPILER_EXPERIMENTAL_XOR_ROOT_QUERY"
_PERIOD_CASES: dict[str, tuple[Fraction, int, Fraction | str]] = {
    "hit": (
        Fraction(1, 53),
        1_000_000,
        Fraction(3796436189738574079067, 43175922129093899096649),
    ),
    "small": (Fraction(1, 7), 1_000_000, Fraction(5, 7)),
    "miss": (Fraction(1, 257), 1_000_000, Fraction(62301, 7456540)),
    "refusal": (Fraction(1, 53), 1, "periodic XOR continuation exceeds work budget"),
}


def check_imports() -> None:
    """Ensure the rational query does not load unrelated spatial owners."""
    if "number_compiler.arithmetic.carry.octal_spatial_action" in sys.modules:
        raise AssertionError("rational query loaded spatial grammar")


def profile_console(
    console: str,
    arguments: list[str],
    profile: Callable[[FrameType, str, object], None],
    counts: dict[str, int],
    resolver: Callable[[], ModuleType | None],
) -> int:
    sys.argv = [console, *arguments]
    try:
        sys.setprofile(profile)
        runpy.run_path(console, run_name="__main__")
    except SystemExit as error:
        return int(error.code or 0)
    finally:
        sys.setprofile(None)
        kernels.octal_word_module = resolver
        print(json.dumps(counts, sort_keys=True), file=sys.stderr)
    return 0


def traced_child(arguments: list[str]) -> None:
    """Run the installed console entry under a profile in this child only."""
    console = str(Path(sys.executable).with_name("number-compiler"))
    calls = {"native": 0, "checks": 0}

    def profile(frame: FrameType, event: str, arg: object) -> None:
        if (
            event == "c_call"
            and getattr(arg, "__name__", "") == "xor_rational_query_action"
        ):
            calls["native"] += 1
        if event == "call" and frame.f_code.co_name == "check_fixed_marker_witness":
            calls["checks"] += 1

    result = profile_console(console, arguments, profile, calls, octal_word_module)
    if arguments[:3] == ["xor2rev8", "--seed", "1/7"]:
        check_imports()
    raise SystemExit(result)


def run_console(
    arguments: list[str],
    enabled: bool,
    *,
    traced: bool = False,
    flag: str = _FLAG,
    child: str = "--traced-child",
) -> tuple[int, str, str, int]:
    env = os.environ.copy()
    env.pop(flag, None)
    if enabled:
        env[flag] = "1"
    console = str(Path(sys.executable).with_name("number-compiler"))
    command = (
        [sys.executable, "-I", "-B", __file__, child, *arguments]
        if traced
        else [console, *arguments]
    )
    started = time.perf_counter_ns()
    result = subprocess.run(
        command, env=env, capture_output=True, text=True, timeout=30
    )
    elapsed = time.perf_counter_ns() - started
    return result.returncode, result.stdout, result.stderr, elapsed


def cli_args(seed: str, family: str = "xor2rev8", *extra: str) -> list[str]:
    return [family, "--seed", seed, "--nth", "2", "--format", "json", *extra]


def boundary() -> int:
    """Find the ordinary API's first successful work budget without tracing."""
    low, high = 1, 100_000
    while high - low > 1:
        mid = (low + high) // 2
        try:
            NumberCompiler(shared_cache=False).xor_real(
                Fraction(1, 7), 2, max_work=mid
            ).high_support()
        except BudgetExhausted:
            low = mid
        else:
            high = mid
    return high


def installed_inventory(mode: str, action: str) -> bool:
    """Authenticate the installed source and expected native entry."""
    if (
        not Path(number_compiler.__file__)
        .resolve()
        .is_relative_to(Path(sys.prefix).resolve())
    ):
        raise ValueError("package is not installed in the active environment")
    native = callable(getattr(octal_word_module(), action, None))
    if native != (mode == "native"):
        raise ValueError("installed query native inventory differs")
    return native


def cycle_child(mode: str) -> None:
    """Measure actual checked returns and native query crossings in one child."""
    native = installed_inventory(mode, "xor_rational_query_action")
    enabled = native and os.environ.get(_FLAG) == "1"
    compiler = NumberCompiler(shared_cache=False)

    def run(
        work: int, source: Fraction = Fraction(1, 2), pairs: int = 60
    ) -> tuple[Fraction | None, dict[str, int], str | None]:
        counts = {"next": 0, "native": 0, "checks": 0}

        def profile(frame: FrameType, event: str, arg: object) -> None:
            if event == "call" and frame.f_code.co_name == "next_rational":
                counts["next"] += 1
            if event == "call" and frame.f_code.co_name == "check_fixed_marker_witness":
                counts["checks"] += 1
            if (
                event == "c_call"
                and getattr(arg, "__name__", "") == "xor_rational_query_action"
            ):
                counts["native"] += 1

        error: str | None = None
        result: Fraction | None = None
        sys.setprofile(profile)
        try:
            result = compiler.xor_real(
                source, 2, max_steps=120, max_work=work
            ).advance_rational(pairs)
        except BudgetExhausted as exc:
            error = str(exc)
        finally:
            sys.setprofile(None)
        return result, counts, error

    value, funded, error = run(1_000_000_000)
    if value != Fraction(5, 32) or error is not None:
        raise ValueError("installed rational cycle differs")
    if (
        funded["next"] != 6
        or funded["native"] != 6 * int(enabled)
        or funded["checks"] < 6
    ):
        raise ValueError("installed rational cycle counters differ")
    value, refused, error = run(1_036_199)
    if value is not None or error != "fixed-marker source exceeds work budget":
        raise ValueError("installed rational cycle first refusal differs")
    if refused["next"] != 2 or refused["native"] != 0:
        raise ValueError("installed rational cycle refusal crossed native")
    cycle_error = error
    long_value, long_counts, error = run(1_000_000, Fraction(1, 53), 1)
    if (
        long_value != Fraction(3796436189738574079067, 43175922129093899096649)
        or error is not None
        or long_counts != {"next": 1, "native": int(enabled), "checks": 4}
    ):
        raise ValueError("installed periodic prefix handoff differs")
    small_value, small_counts, error = run(1_000_000, Fraction(1, 7), 1)
    if (
        small_value != Fraction(5, 7)
        or error is not None
        or small_counts != {"next": 1, "native": int(enabled), "checks": 4}
    ):
        raise ValueError("installed short periodic control differs")
    miss_value, miss_counts, error = run(1_000_000, Fraction(1, 257), 1)
    if (
        miss_value != Fraction(62301, 7456540)
        or error is not None
        or miss_counts != {"next": 1, "native": 0, "checks": 4}
    ):
        raise ValueError("installed funded periodic miss differs")
    value, short_refusal, error = run(1, Fraction(1, 53), 1)
    if value is not None or error is None or short_refusal["native"] != 0:
        raise ValueError("installed periodic refusal entered native code")
    print(
        json.dumps(
            {
                "funded": funded,
                "refused": refused,
                "long": long_counts,
                "small": small_counts,
                "miss": miss_counts,
                "short_refusal": short_refusal,
                "error": cycle_error,
            },
            sort_keys=True,
        )
    )


def cycle_cli_controls(native: bool) -> dict[str, object]:
    """Check each exact source edge using the public two-step CLI."""
    for seed, expected in (
        ("1/2", Fraction(17, 32)),
        ("17/32", Fraction(5, 8)),
        ("5/8", Fraction(5, 32)),
        ("5/32", Fraction(17, 32)),
    ):
        command = cli_args(seed)
        off = run_console(command, False)
        on = run_console(command, True)
        trace = run_console(command, True, traced=True)
        if off[0] != 0 or off[:2] != on[:2] or trace[:2] != on[:2]:
            raise ValueError("installed cycle edge CLI differs")
        packet = json.loads(on[1])
        remainder = expected.numerator
        digits: list[str] = []
        for _ in range(24):
            digit, remainder = divmod(8 * remainder, expected.denominator)
            digits.append(str(digit))
        if packet["integer_component"] != "0" or packet["fractional_octal"] != "".join(
            digits
        ):
            raise ValueError("installed cycle edge differs from rational oracle")
        if json.loads(trace[2].splitlines()[-1]) != {
            "native": int(native),
            "checks": 3,
        }:
            raise ValueError("installed cycle edge native/check counters differ")
    refusal = ["xor2rev8", "--seed", "1/2", "--nth", "4", "--format", "json"]
    off = run_console(refusal, False)
    on = run_console(refusal, True)
    trace = run_console(refusal, True, traced=True)
    if (
        off[0] != 2
        or off[:2] != on[:2]
        or trace[:2] != on[:2]
        or json.loads(trace[2].splitlines()[-1])["native"] != 0
    ):
        raise ValueError("installed cycle CLI first refusal differs")
    child = run_console(
        ["native" if native else "pure"], True, traced=True, child="--cycle-child"
    )
    if child[0] != 0:
        raise ValueError("installed cycle API child failed: " + child[2])
    child_off = run_console(
        ["native" if native else "pure"], False, traced=True, child="--cycle-child"
    )
    if child_off[0] != 0:
        raise ValueError("installed disabled cycle API child failed: " + child_off[2])
    result = cast(dict[str, object], json.loads(child[1]))
    result["flag_off"] = json.loads(child_off[1])
    for enabled in (False, True):
        for case in ("miss", "small", "refusal"):
            admission = run_console(
                ["native" if native else "pure", case],
                enabled,
                traced=True,
                child="--admission-child",
            )
            if admission[0] != 0:
                raise ValueError(
                    "installed rational admission child failed: " + admission[2]
                )
    return result


def admission_child(mode: str, case: str) -> None:
    """Check a fresh process before any optional query owner is imported."""
    query_module = "number_compiler.sequences.xor_rev8.fixed_marker_native_query"
    if query_module in sys.modules:
        raise ValueError("native rational query owner was imported before admission")
    if case not in ("miss", "small", "refusal"):
        raise ValueError("unknown rational admission case")
    source, work, expected = _PERIOD_CASES[case]
    value = NumberCompiler(shared_cache=False).xor_real(source, 2, max_work=work)
    result: Fraction | str
    try:
        result = value.next_rational()
    except BudgetExhausted as error:
        result = str(error)
    if result != expected:
        raise ValueError("installed rational admission result differs")
    imported = query_module in sys.modules
    native = installed_inventory(mode, "xor_rational_query_action")
    expected_import = native and os.environ.get(_FLAG) == "1" and case == "small"
    if imported != expected_import:
        raise ValueError("installed rational admission imported unexpected query owner")
    print(json.dumps({"case": case, "imported": imported}, sort_keys=True))


def period_timing_child(mode: str, case: str) -> None:
    """Time one cold and consecutive API reads in a fresh unprofiled child."""
    compiler = NumberCompiler(shared_cache=False)
    if case not in _PERIOD_CASES:
        raise ValueError("unknown periodic timing case")
    source, work, expected = _PERIOD_CASES[case]
    value = compiler.xor_real(source, 2, max_work=work)
    action = value.next_rational
    first: list[int] = []
    second: list[int] = []

    def read(action: Callable[[], Fraction]) -> Fraction | str:
        try:
            return action()
        except BudgetExhausted as error:
            return str(error)

    for _ in range(30):
        start = time.perf_counter_ns()
        a = read(action)
        middle = time.perf_counter_ns()
        b = read(action)
        end = time.perf_counter_ns()
        if a != expected or b != expected:
            raise ValueError("periodic timing result differs")
        first.append(middle - start)
        second.append(end - middle)
    # Verify wheel provenance after, so a native import is part of cold time.
    installed_inventory(mode, "xor_rational_query_action")
    print(
        json.dumps(
            {
                "case": case,
                "native_flag": os.environ.get(_FLAG),
                "cold_first_ns": first[0],
                "cold_second_ns": second[0],
                "first_median_ns": statistics.median(first),
                "second_median_ns": statistics.median(second),
                "pairs": len(first),
            },
            sort_keys=True,
        )
    )


def main() -> None:
    if len(sys.argv) == 4 and sys.argv[1] == "--admission-child":
        admission_child(sys.argv[2], sys.argv[3])
        return
    if len(sys.argv) == 4 and sys.argv[1] == "--period-timing-child":
        period_timing_child(sys.argv[2], sys.argv[3])
        return
    if len(sys.argv) == 3 and sys.argv[1] == "--cycle-child":
        cycle_child(sys.argv[2])
        return
    if len(sys.argv) > 1 and sys.argv[1] == "--traced-child":
        traced_child(sys.argv[2:])
        return
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", choices=("native", "pure"), required=True)
    args = parser.parse_args()
    native = installed_inventory(args.mode, "xor_rational_query_action")
    os.environ.pop(_FLAG, None)
    os.environ.pop("NUMBER_COMPILER_REV8_WORD_RAM", None)
    records: list[dict[str, object]] = []
    for family, seed in (
        ("xor2rev8", "1/2"),
        ("xor2rev8", "9/8"),
        ("xor3rev8", "1/8"),
        ("xor2rev8", "1/3"),
        ("xor2rev8", "1/7"),
        ("xor2rev8", "5/19"),
        ("xor2rev8", "8/7"),
        ("xor2rev8", "862/7"),
        ("xor3rev8", "1/7"),
        ("xor3rev8", "2/5"),
        ("xor3rev8", "4/7"),
        ("xor3rev8", "8/7"),
        ("xor3rev8", "862/7"),
    ):
        command = cli_args(seed, family)
        off = run_console(command, False)
        on = run_console(command, True)
        trace = run_console(command, True, traced=True)
        if off[0] != 0 or on[0] != 0 or off[1] != on[1] or trace[:2] != on[:2]:
            raise ValueError("installed XOR CLI result differs")
        counts = json.loads(trace[2].splitlines()[-1])
        if counts != {"native": int(native), "checks": 3}:
            raise ValueError("installed XOR CLI native/check counts differ")
        timings: list[list[int]] = [[], []]
        for pair in range(7):
            for enabled in (False, True) if pair % 2 == 0 else (True, False):
                result = run_console(command, enabled)
                if result[:2] != off[:2]:
                    raise ValueError("timed XOR CLI output differs")
                timings[int(enabled)].append(result[3])
        records.append(
            {
                "seed": seed,
                "family": family,
                "counts": counts,
                "off_ns": statistics.median(timings[0]),
                "on_ns": statistics.median(timings[1]),
            }
        )
    divisions: dict[str, tuple[int, int]] = {}
    if native:
        module = octal_word_module()
        kernel = getattr(module, "xor_rational_query_action", None)
        if not callable(kernel):
            raise ValueError("installed rational query disappeared")
        for numerator, denominator, multiplier in (
            (1, 2, 2),
            (9, 8, 2),
            (1, 8, 3),
            (1, 7, 2),
        ):
            packet: object = kernel(numerator, denominator, 8, 24, 32, multiplier)
            if type(packet) is not tuple:
                raise ValueError("invalid installed rational division packet")
            fields = cast(tuple[object, ...], packet)
            source_digits, source_divmods = fields[2], fields[-1]
            if type(source_digits) is not int or type(source_divmods) is not int:
                raise ValueError("invalid installed rational division packet")
            if source_divmods != (source_digits if denominator == 7 else 1):
                raise ValueError("installed rational division count differs")
            divisions[f"{numerator}/{denominator}x{multiplier}"] = (
                source_digits,
                source_divmods,
            )
    cutoff = boundary()
    for command, attempted in (
        (cli_args("1/7", "xor2rev8", "--xor-max-cut-work", str(cutoff - 1)), False),
        (cli_args("1/7", "xor2rev8", "--xor-max-cut-work", str(cutoff)), False),
        (cli_args("1/7", "xor2rev8", "--max-state-bits", "127"), False),
        (cli_args("2/5", "xor2rev8", "--xor-tail-limit", "1"), True),
        (cli_args("65536/7"), False),
        (cli_args("1/3", "xor3rev8"), False),
        (cli_args("1/4", "xor3rev8"), True),
        (cli_args("5/19", "xor3rev8"), True),
        (cli_args("sqrt(2)"), False),
        (cli_args("120+pi"), False),
    ):
        off = run_console(command, False)
        on = run_console(command, True)
        trace = run_console(command, True, traced=True)
        if (
            off[:2] != on[:2]
            or trace[:2] != on[:2]
            or json.loads(trace[2].splitlines()[-1])["native"]
            != int(native and attempted)
        ):
            raise ValueError("installed XOR fallback or refusal differs")
    print(
        json.dumps(
            {
                "mode": args.mode,
                "boundary": cutoff,
                "cases": records,
                "source_divmods": divisions,
                "cycle": cycle_cli_controls(native),
            },
            sort_keys=True,
        )
    )


def root_trace_child(arguments: list[str]) -> None:
    """Observe actual native entry and independent checked witnesses."""
    console = str(Path(sys.executable).with_name("number-compiler"))
    calls = {
        "native": 0,
        "checks": 0,
        "issuer_isqrt": 0,
        "issuer_anchor_trials": 0,
        "python_isqrt": 0,
        "normalization_isqrt": 0,
        "checker_isqrt": 0,
        "issuer_shifts": 0,
        "issuer_divisions": 0,
        "issuer_native_divisions": 0,
        "issuer_digits": 0,
        "issuer_trials": 0,
        "issuer_limb_ops": 0,
        "numerator_root": 0,
        "denominator_root": 0,
        "whole_root": 0,
    }
    module = octal_word_module()
    kernel = getattr(module, "xor_root_query_action", None)
    original_resolver = kernels.octal_word_module
    if callable(kernel):

        def counted(*args: object) -> object:
            packet: object = kernel(*args)
            if type(packet) is not tuple:
                return packet
            fields = cast(tuple[object, ...], packet)
            if len(fields) == 16:
                (
                    roots,
                    shifts,
                    divisions,
                    numerator,
                    denominator,
                    native_divisions,
                    digits,
                    trials,
                    limb_ops,
                    anchor_trials,
                ) = fields[6:]

                whole = fields[5]
                if (
                    type(roots) is int
                    and type(shifts) is int
                    and type(divisions) is int
                    and type(numerator) is int
                    and type(denominator) is int
                    and type(native_divisions) is int
                    and type(digits) is int
                    and type(trials) is int
                    and type(limb_ops) is int
                    and type(anchor_trials) is int
                    and type(whole) is int
                ):
                    calls["issuer_isqrt"] += roots
                    calls["issuer_anchor_trials"] += anchor_trials
                    calls["issuer_shifts"] += shifts
                    calls["issuer_divisions"] += divisions
                    calls["issuer_native_divisions"] += native_divisions
                    calls["issuer_digits"] += digits
                    calls["issuer_trials"] += trials
                    calls["issuer_limb_ops"] += limb_ops
                    calls["numerator_root"] = numerator
                    calls["denominator_root"] = denominator
                    calls["whole_root"] = whole
            return fields

        proxy = ModuleType("root_probe")
        vars(proxy)["xor_root_query_action"] = counted
        kernels.octal_word_module = lambda: proxy

    def profile(frame: FrameType, event: str, arg: object) -> None:
        if (
            event == "c_call"
            and getattr(arg, "__name__", "") == "xor_root_query_action"
        ):
            calls["native"] += 1
        if event == "c_call" and arg is isqrt:
            calls["python_isqrt"] += 1
            caller = frame.f_back
            if caller is not None and caller.f_back is not None:
                owner = caller.f_back.f_code.co_name
                if owner == "normalize_xor_ordinary_seed":
                    calls["normalization_isqrt"] += 1
                elif owner == "check":
                    calls["checker_isqrt"] += 1
        if event == "call" and frame.f_code.co_name == "check_fixed_marker_witness":
            calls["checks"] += 1

    result = profile_console(console, arguments, profile, calls, original_resolver)
    raise SystemExit(result)


def root_main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", choices=("native", "pure"), required=True)
    args = parser.parse_args()
    native = installed_inventory(args.mode, "xor_root_query_action")
    run_root = partial(run_console, flag=_ROOT_FLAG, child="--traced-root-child")
    os.environ.pop(_ROOT_FLAG, None)
    records: list[dict[str, object]] = []
    for family, seed in (
        ("xor2rev8", "sqrt(2)"),
        ("xor3rev8", "sqrt(2)"),
        ("xor2rev8", "sqrt(8)"),
        ("xor3rev8", "sqrt(8)"),
        ("xor2rev8", "120+pi"),
        ("xor3rev8", "120+pi"),
    ):
        command = [family, "--seed", seed, "--nth", "2", "--format", "json"]
        off = run_root(command, False)
        on = run_root(command, True)
        traced = run_root(command, True, traced=True)
        expected_hit = native and seed != "120+pi"
        counts = json.loads(traced[2].splitlines()[-1])
        if (
            off[0] != 0
            or off[:2] != on[:2]
            or on[:2] != traced[:2]
            or counts["native"] != int(expected_hit)
        ):
            raise ValueError("installed XOR root CLI result or native entry differs")
        if expected_hit and (
            counts["checks"] != 3
            or counts["python_isqrt"] != 2
            or counts["normalization_isqrt"] != 1
            or counts["checker_isqrt"] != 1
            or counts["issuer_isqrt"] != 0
            or counts["issuer_anchor_trials"] != 8
            or counts["issuer_shifts"] != 0
            or counts["issuer_divisions"] != 0
            or counts["issuer_digits"] != 32
            or not 32 <= counts["issuer_trials"] <= 256
            or counts["issuer_limb_ops"] != 8 * 32 + 6 * counts["issuer_trials"]
            or counts["issuer_native_divisions"] != 1
            or counts["numerator_root"] != (1 if seed == "sqrt(2)" else 2)
            or counts["denominator_root"] != 1
            or counts["whole_root"] != (1 if seed == "sqrt(2)" else 2)
        ):
            raise ValueError("installed XOR root witness count differs")
        timings: list[list[int]] = [[], []]
        for pair in range(3):
            for enabled in (False, True) if pair % 2 == 0 else (True, False):
                result = run_root(command, enabled)
                if result[:2] != off[:2]:
                    raise ValueError("timed root console output differs")
                timings[int(enabled)].append(result[3])
        records.append(
            {
                "family": family,
                "seed": seed,
                "counts": counts,
                "cold_off_ns": off[3],
                "cold_on_ns": on[3],
                "paired_off_ns": statistics.median(timings[0]),
                "paired_on_ns": statistics.median(timings[1]),
            }
        )
    for extra, status in (
        (("--max-state-bits", "255"), 0),
        (("--xor-max-cut-work", "1"), 2),
        (("--xor-tail-limit", "1"), 2),
    ):
        command = [
            "xor2rev8",
            "--seed",
            "sqrt(2)",
            "--nth",
            "2",
            "--format",
            "json",
            *extra,
        ]
        off = run_root(command, False)
        on = run_root(command, True)
        if off[0] != status or off[:3] != on[:3]:
            raise ValueError("installed XOR root refusal differs")
    warm: list[dict[str, object]] = []
    for multiplier, radicand in ((2, 2), (2, 8), (3, 2), (3, 8)):
        compiler = NumberCompiler(shared_cache=True)
        source = RootSeed(2, Fraction(radicand))
        os.environ.pop(_ROOT_FLAG, None)
        expected = compiler.xor_real(source, multiplier).high_support()
        measurements: dict[str, list[int]] = {
            "warm_off": [],
            "warm_on": [],
            "polluted_off": [],
            "polluted_on": [],
        }
        for polluted in (False, True):
            for pair in range(8):
                for enabled in (False, True) if pair % 2 == 0 else (True, False):
                    if enabled:
                        os.environ[_ROOT_FLAG] = "1"
                    else:
                        os.environ.pop(_ROOT_FLAG, None)
                    if polluted:
                        compiler.xor_real(Fraction(8, 7), multiplier).high_support()
                    started = time.perf_counter_ns()
                    actual = compiler.xor_real(source, multiplier).high_support()
                    elapsed = time.perf_counter_ns() - started
                    if actual != expected:
                        raise ValueError("warm root result differs")
                    label = ("polluted" if polluted else "warm") + (
                        "_on" if enabled else "_off"
                    )
                    measurements[label].append(elapsed)
        warm.append(
            {
                "radicand": radicand,
                "multiplier": multiplier,
                **{
                    key + "_median_ns": statistics.median(values)
                    for key, values in measurements.items()
                },
            }
        )
    print(
        json.dumps({"mode": args.mode, "cases": records, "warm": warm}, sort_keys=True)
    )


def pi_trace_child(arguments: list[str]) -> None:
    """Profile the actual installed pi entry and its independent checks."""
    console = str(Path(sys.executable).with_name("number-compiler"))
    counts = {
        "native": 0,
        "checks": 0,
        "refinements": 0,
        "divisions": 0,
        "chunks": 0,
        "floor_0": 0,
        "floor_8": 0,
        "floor_16": 0,
        "floor_32": 0,
    }
    kernel = getattr(octal_word_module(), "xor_pi_query_action", None)
    resolver = kernels.octal_word_module
    if callable(kernel):

        def counted(*args: object) -> object:
            packet: object = kernel(*args)
            if type(packet) is not tuple:
                return packet
            fields = cast(tuple[object, ...], packet)
            if len(fields) == 9:
                for key, value in zip(
                    ("refinements", "divisions", "chunks"), fields[6:9], strict=True
                ):
                    if type(value) is not int:
                        raise ValueError("invalid pi counter")
                    counts[key] += value
            return fields

        proxy = ModuleType("pi_probe")
        vars(proxy)["xor_pi_query_action"] = counted
        kernels.octal_word_module = lambda: proxy

    def profile(frame: FrameType, event: str, arg: object) -> None:
        if event == "c_call" and getattr(arg, "__name__", "") == "xor_pi_query_action":
            counts["native"] += 1
        if event == "call" and frame.f_code.co_name == "check_fixed_marker_witness":
            counts["checks"] += 1
        if event == "call" and frame.f_code.co_name == "pi_scaled_floor":
            precision = frame.f_locals.get("digits")
            if type(precision) is int and f"floor_{precision}" in counts:
                counts[f"floor_{precision}"] += 1

    result = profile_console(console, arguments, profile, counts, resolver)
    raise SystemExit(result)


def compare_real_console(
    command: list[str], *, flag: str, child: str
) -> tuple[str, dict[str, int], int, int]:
    run = partial(run_console, flag=flag, child=child)
    off = run(command, False)
    on = run(command, True)
    traced = run(command, True, traced=True)
    if off[0] != 0 or off[:2] != on[:2] or on[:2] != traced[:2]:
        raise ValueError("installed XOR real output differs")
    return on[1], json.loads(traced[2].splitlines()[-1]), off[3], on[3]


def pi_main() -> None:
    from number_compiler.arithmetic.fields.certified_pi import PiOffset

    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", choices=("native", "pure"), required=True)
    args = parser.parse_args()
    native = installed_inventory(args.mode, "xor_pi_query_action")
    flag = "NUMBER_COMPILER_EXPERIMENTAL_XOR_PI_QUERY"
    run_pi = partial(run_console, flag=flag, child="--traced-pi-child")
    records: list[dict[str, object]] = []
    for family in ("xor2rev8", "xor3rev8"):
        command = cli_args("120+pi", family)
        payload, counts, off_ns, on_ns = compare_real_console(
            command, flag=flag, child="--traced-pi-child"
        )
        packet = json.loads(payload)
        expected = (
            (277, "551633205051367512517517")
            if family == "xor2rev8"
            else (3751, "400656605402166551234270")
        )
        if (int(packet["integer_component"]), packet["fractional_octal"]) != expected:
            raise ValueError("installed XOR pi oracle differs")
        if counts["native"] != int(native) or counts["checks"] != 3:
            raise ValueError("installed XOR pi entry or independent checks differ")
        if native and (
            counts["refinements"] != 4
            or any(counts[f"floor_{precision}"] != 1 for precision in (0, 8, 16, 32))
            or not 1 <= counts["divisions"] <= 10_000
            or counts["chunks"] != 6 * counts["divisions"]
        ):
            raise ValueError("installed XOR pi source work differs")
        refusal = run_pi(
            cli_args("1+pi", family, "--xor-tail-limit", "1"), True, traced=True
        )
        refusal_counts = json.loads(refusal[2].splitlines()[-1])
        if family == "xor2rev8" and (refusal[0] == 0 or refusal_counts["native"] != 0):
            raise ValueError("pi early refusal reached native entry")
        multiplier = int(family[3])
        warm: dict[str, int] = {}
        for label, enabled in (("off", False), ("on", True), ("polluted", True)):
            if enabled:
                os.environ[flag] = "1"
            else:
                os.environ.pop(flag, None)
            compiler = NumberCompiler(shared_cache=False)
            if label == "polluted":
                compiler.xor_real(PiOffset(1), multiplier).high_support()
            durations: list[int] = []
            for _ in range(5):
                started = time.perf_counter_ns()
                compiler.xor_real(PiOffset(120), multiplier).high_support()
                durations.append(time.perf_counter_ns() - started)
            warm[label] = int(statistics.median(durations))
        records.append(
            {
                "family": family,
                "counts": counts,
                "cold_off_ns": off_ns,
                "cold_on_ns": on_ns,
                "warm_ns": warm,
            }
        )
    print(json.dumps({"mode": args.mode, "cases": records}, sort_keys=True))


def real_trace_child(arguments: list[str], kind: str) -> None:
    """Trace the installed certified source entry and independent checks."""
    console = str(Path(sys.executable).with_name("number-compiler"))
    calls = {"native": 0, "checks": 0}
    if kind == "e" and arguments[:1] == ["--tamper-e-source"]:
        del arguments[0]
        original = getattr(octal_word_module(), "xor_e_query_action", None)
        if not callable(original):
            raise ValueError("native e issuer is required for tamper control")

        def changed(*fields: int) -> object:
            packet = original(*fields)
            if type(packet) is not tuple:
                raise ValueError("native e proposal missing")
            bands, *accounting = cast(tuple[object, ...], packet)
            first, *later = cast(tuple[object, ...], bands)
            source, *response = cast(tuple[object, ...], first)
            if not isinstance(source, bytes) or not source:
                raise ValueError("expected nonempty native e source")
            forged = bytes([source[0] ^ 1]) + source[1:]
            return (((forged, *response), *later), *accounting)

        proxy = ModuleType("e_tamper_probe")
        vars(proxy)["xor_e_query_action"] = changed
        kernels.octal_word_module = lambda: proxy

    def profile(frame: FrameType, event: str, arg: object) -> None:
        if (
            event == "c_call"
            and getattr(arg, "__name__", "") == f"xor_{kind}_query_action"
        ):
            calls["native"] += 1
        if event == "call" and frame.f_code.co_name == "check_fixed_marker_witness":
            calls["checks"] += 1

    result = profile_console(console, arguments, profile, calls, octal_word_module)
    raise SystemExit(result)


def real_main(kind: str) -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", choices=("native", "pure"), required=True)
    args = parser.parse_args()
    native = installed_inventory(args.mode, f"xor_{kind}_query_action")
    flag = (
        _ROOT_FLAG if kind == "affine" else "NUMBER_COMPILER_EXPERIMENTAL_XOR_E_QUERY"
    )
    run_real = partial(run_console, flag=flag, child=f"--traced-{kind}-child")
    for other in (
        _ROOT_FLAG,
        "NUMBER_COMPILER_EXPERIMENTAL_XOR_PI_QUERY",
        "NUMBER_COMPILER_EXPERIMENTAL_XOR_E_QUERY",
    ):
        os.environ.pop(other, None)
    records: list[dict[str, object]] = []
    for family in ("xor2rev8", "xor3rev8"):
        for seed in ("phi", "sqrt(2)", "e", "120+e", "120+pi", "997+pi"):
            command = [family, "--seed", seed, "--nth", "2", "--format", "json"]
            _, counts, off_ns, on_ns = compare_real_console(
                command, flag=flag, child=f"--traced-{kind}-child"
            )
            hit = native and (
                seed == "phi" if kind == "affine" else seed in ("e", "120+e")
            )
            if counts["native"] != int(hit) or (hit and counts["checks"] != 3):
                raise ValueError("installed real source or witness count differs")
            records.append(
                {
                    "family": family,
                    "seed": seed,
                    "counts": counts,
                    "cold_off_ns": off_ns,
                    "cold_on_ns": on_ns,
                }
            )
        if native and kind == "e":
            tamper = run_real(
                [
                    "--tamper-e-source",
                    family,
                    "--seed",
                    "e",
                    "--nth",
                    "2",
                    "--format",
                    "json",
                ],
                True,
                traced=True,
            )
            if tamper[0] != 2 or "prefix mismatch" not in tamper[2]:
                raise ValueError("installed e source tamper was accepted")
        for extra, status in (
            (("--max-state-bits", "255"), 0),
            (("--xor-max-cut-work", "1"), 2),
            (("--xor-tail-limit", "1"), 2),
        ):
            command = [
                family,
                "--seed",
                "phi" if kind == "affine" else "e",
                "--nth",
                "2",
                "--format",
                "json",
                *extra,
            ]
            off = run_real(command, False)
            on = run_real(command, True)
            if off[0] != status or off[:2] != on[:2]:
                raise ValueError("installed real refusal differs")
    print(json.dumps({"mode": args.mode, "cases": records}, sort_keys=True))


if __name__ == "__main__":
    if sys.argv[1:] == ["--source-child"]:
        from number_compiler.api.cli import main as cli_main

        if cli_main(cli_args("1/7")) != 0:
            raise AssertionError("rational source query failed")
        check_imports()
    elif len(sys.argv) > 1 and sys.argv[1] == "--traced-affine-child":
        real_trace_child(sys.argv[2:], "affine")
    elif len(sys.argv) > 1 and sys.argv[1] == "--traced-e-child":
        real_trace_child(sys.argv[2:], "e")
    elif len(sys.argv) > 1 and sys.argv[1] == "--traced-root-child":
        root_trace_child(sys.argv[2:])
    elif len(sys.argv) > 1 and sys.argv[1] == "--traced-pi-child":
        pi_trace_child(sys.argv[2:])
    elif len(sys.argv) > 2 and sys.argv[1:3] == ["--kind", "affine"]:
        del sys.argv[1:3]
        real_main("affine")
    elif len(sys.argv) > 2 and sys.argv[1:3] == ["--kind", "e"]:
        del sys.argv[1:3]
        real_main("e")
    elif len(sys.argv) > 2 and sys.argv[1:3] == ["--kind", "pi"]:
        del sys.argv[1:3]
        pi_main()
    elif len(sys.argv) > 2 and sys.argv[1:3] == ["--kind", "root"]:
        del sys.argv[1:3]
        root_main()
    else:
        main()
