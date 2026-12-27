"""Exercise the installed backward radix source and reverse/add consumer."""

from __future__ import annotations

import json
import os
import sys
from collections.abc import Callable
from contextlib import redirect_stdout
from fractions import Fraction
from importlib.metadata import distribution
from io import StringIO
from pathlib import Path
from types import FrameType
from typing import Any

import number_compiler
from number_compiler.arithmetic.fields.backward_radix import (
    backward_radix_work_bound,
    checked_backward_band,
)
from number_compiler.arithmetic.fields.certified_real import (
    golden_ratio,
    signed_affine_binary_band,
)
from number_compiler.kernels import reflected_multiply_module, reverse_quotients_module
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse import rational

_FLAG = "NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX"


def trace_source(calls: dict[str, int]) -> Callable[[FrameType, str, object], None]:

    def trace(frame: FrameType, event: str, value: object) -> None:
        if (
            event == "c_call"
            and getattr(value, "__name__", "") == "backward_radix_band"
        ):
            calls["native"] += 1
        if (
            event == "call"
            and frame.f_code.co_name == "_next"
            and frame.f_globals.get("__name__") == rational.__name__
        ):
            calls["forward"] += 1

    return trace


def trace_calls(calls: list[str]) -> Callable[[FrameType, str, object], None]:
    def trace(_frame: FrameType, event: str, value: object) -> None:
        name = getattr(value, "__name__", "")
        if event == "c_call" and name in ("signed_affine_binary", "isqrt"):
            calls.append(name)

    return trace


def signed_binary_checks(mode: str, cli_main: Callable[..., int]) -> int:
    extension = reflected_multiply_module()
    if callable(getattr(extension, "signed_affine_binary", None)) != (mode == "native"):
        raise AssertionError("signed binary extension inventory mismatch")
    if extension is not None and not Path(
        str(extension.__file__)
    ).resolve().is_relative_to(Path(sys.prefix).resolve()):
        raise AssertionError("signed binary extension must be installed")
    flag = "NUMBER_COMPILER_EXPERIMENTAL_SIGNED_BINARY_NATIVE"
    sources = (
        (Fraction(3, 2), False),
        (Fraction(9, 4), True),
        (Fraction(2), True),
        (golden_ratio(), False),
    )
    hits = 0
    for source, root in sources:
        for coefficient, offset in ((1, 0), (-1, 4), (3, 0), (2, -1)):
            os.environ.pop(flag, None)
            expected = signed_affine_binary_band(
                source,
                coefficient,
                offset,
                -2,
                10,
                max_state_bits=1024,
                max_work=100_000,
                quadratic_radicand=root,
            )
            os.environ[flag] = "1"
            calls: list[str] = []

            sys.setprofile(trace_calls(calls))
            try:
                actual = signed_affine_binary_band(
                    source,
                    coefficient,
                    offset,
                    -2,
                    10,
                    max_state_bits=1024,
                    max_work=100_000,
                    quadratic_radicand=root,
                )
            finally:
                sys.setprofile(None)
            if actual != expected:
                raise AssertionError("native and reference signed bands differ")
            native_calls = calls.count("signed_affine_binary")
            if native_calls != (1 if mode == "native" else 0):
                raise AssertionError(f"unexpected native call count: {calls}")
            if mode == "native" and "isqrt" in calls:
                raise AssertionError("native source repeated Python isqrt")
            hits += native_calls
    try:
        signed_affine_binary_band(
            Fraction(2),
            1,
            0,
            0,
            10,
            max_state_bits=1024,
            max_work=1,
            quadratic_radicand=True,
        )
    except BudgetExhausted:
        pass
    else:
        raise AssertionError("unfunded source was accepted")
    for seed in ("sqrt(2)", "phi", "3/2", "5/4"):
        for law, tick in (
            ("complement_reflected", "1"),
            ("zero_padded", "1"),
            ("zero_padded", "3"),
        ):
            args = [
                "reverse-add",
                "--base",
                "2",
                "--seed",
                seed,
                "--nth",
                tick,
                "--backward-source",
                law,
                "--format",
                "json",
            ]
            os.environ.pop(flag, None)
            with redirect_stdout(StringIO()) as reference:
                if cli_main(args, shared_cache=False):
                    raise AssertionError("reference CLI failed")
            os.environ[flag] = "1"
            calls = []
            with redirect_stdout(StringIO()) as selected:
                sys.setprofile(trace_calls(calls))
                try:
                    status = cli_main(args, shared_cache=False)
                finally:
                    sys.setprofile(None)
            if status or selected.getvalue() != reference.getvalue():
                raise AssertionError("marked CLI output changed")
            if calls.count("signed_affine_binary") != int(mode == "native"):
                raise AssertionError("wrong signed binary CLI route")
    os.environ.pop(flag, None)
    return hits


def main() -> None:
    mode = sys.argv[1]
    if mode not in ("native", "pure"):
        raise ValueError("expected installed native or pure mode")
    if (
        not Path(number_compiler.__file__)
        .resolve()
        .is_relative_to(Path(sys.prefix).resolve())
    ):
        raise ValueError("number-compiler is not installed in this environment")
    module = reverse_quotients_module()
    native = callable(getattr(module, "backward_radix_band", None))
    if native != (mode == "native"):
        raise ValueError("installed backward radix inventory differs")
    if module is not None:
        location = getattr(module, "__file__", None)
        if type(location) is not str or not Path(location).resolve().is_relative_to(
            Path(sys.prefix).resolve()
        ):
            raise ValueError("native backward radix module is not installed")
    (entry_point,) = distribution("number-compiler").entry_points.select(
        group="console_scripts", name="number-compiler"
    )
    cli = entry_point.load()
    signed_hits = signed_binary_checks(mode, cli)

    def request(args: list[str]) -> tuple[int, dict[str, Any], dict[str, int]]:
        calls = {"native": 0, "forward": 0}
        output = StringIO()
        with redirect_stdout(output):
            sys.setprofile(trace_source(calls))
            try:
                status = cli(args)
            finally:
                sys.setprofile(None)
        return status, json.loads(output.getvalue()), calls

    records: list[dict[str, object]] = []
    for radix, seed, first, second, forward, native_second in (
        (12, "1/360", "2333/10440", "11693/10440", 6, 2),
        (10, "10/13", "73/91", "145/91", 6, 2),
        (10, "1/11", "1", "2", 2, 1),
    ):
        for tick, expected in ((1, first), (2, second)):
            answers: list[object] = []
            for enabled in (False, True):
                if enabled:
                    os.environ[_FLAG] = "1"
                else:
                    os.environ.pop(_FLAG, None)
                status, packet, calls = request(
                    [
                        "reverse-add",
                        "--seed",
                        seed,
                        "--nth",
                        str(tick),
                        "--base",
                        str(radix),
                        "--format",
                        "json",
                    ]
                )
                if status != 0:
                    raise ValueError("installed reverse/add request failed")
                if packet["value"] != expected:
                    raise ValueError("installed reverse/add result differs")
                hits = (1 if tick == 1 else native_second) if enabled and native else 0
                forward_count = forward if tick == 1 or seed == "1/11" else 2 * forward
                if calls != {"native": hits, "forward": forward_count}:
                    raise ValueError(
                        f"installed reverse/add source work differs: {calls}"
                    )
                answers.append(packet)
                records.append(
                    {
                        "radix": radix,
                        "seed": seed,
                        "tick": tick,
                        "enabled": enabled,
                        "calls": calls,
                    }
                )
            if answers[0] != answers[1]:
                raise ValueError("installed reverse/add fallback changed result")
    # The first source has a six-digit exact endpoint cycle 901098.
    # The final case is deliberately unresolved by the one-digit lookahead.
    selected_records: list[dict[str, object]] = []
    for seed, start, count, expected_digits, scalar_steps, native_steps in (
        ("1/7", 1, 8, [9, 0, 1, 0, 9, 8, 9, 0], 14, 0),
        ("1/7", 2**40 + 17, 8, [1, 0, 9, 8, 9, 0, 1, 0], 14, 0),
        ("1/11", 1, 1, [0], 3, 3),
        ("1/11", 1, 2, [0, 0], 4, 0),
        ("203/15873", 1, 6, [0] * 6, 12, 0),
        ("11789/999999", 1, 6, [9, 9, 8, 8, 9, 9], 12, 0),
        ("13789/999999", 1, 6, [0, 0, 1, 1, 0, 0], 12, 0),
    ):
        answers = []
        for enabled in (False, True):
            if enabled:
                os.environ[_FLAG] = "1"
            else:
                os.environ.pop(_FLAG, None)
            status, packet, calls = request(
                [
                    "reverse-add",
                    "--seed",
                    seed,
                    "--nth",
                    "1",
                    "--spatial-band-start",
                    str(start),
                    "--spatial-band-count",
                    str(count),
                    "--format",
                    "json",
                ]
            )
            if status != 0:
                raise ValueError("installed reverse/add window failed")
            if packet["info"]["spatial.digit-band"]["digits"] != expected_digits:
                raise ValueError("installed reverse/add window differs")
            active = enabled and native
            expected_calls = {
                "native": int(active),
                "forward": native_steps if active else scalar_steps,
            }
            if calls != expected_calls:
                raise ValueError(f"installed reverse/add window work differs: {calls}")
            answers.append(packet)
            selected_records.append(
                {"seed": seed, "start": start, "enabled": enabled, "calls": calls}
            )
        if answers[0] != answers[1]:
            raise ValueError("selected reverse/add fallback changed result")
    for seed, count, expected_digits, scalar_steps, first_steps, native_entries in (
        ("1/9", 8, [4] * 8, 10, 0, 1),
        ("1/7", 8, [7, 9, 1, 2, 0, 8, 7, 9], 20, 0, 1),
        ("1/13", 8, [8, 0, 2, 1, 9, 7, 8, 0], 20, 0, 1),
        ("1/11", 8, [0] * 8, 10, 0, 1),
        ("1/11", 1, [0], 3, 0, 1),
        ("203/15873", 6, [0] * 6, 12, 0, 1),
    ):
        answers = []
        for enabled in (False, True):
            if enabled:
                os.environ[_FLAG] = "1"
            else:
                os.environ.pop(_FLAG, None)
            status, packet, calls = request(
                [
                    "reverse-add",
                    "--seed",
                    seed,
                    "--nth",
                    "2",
                    "--spatial-band-start",
                    "1",
                    "--spatial-band-count",
                    str(count),
                    "--format",
                    "json",
                ]
            )
            if (
                status != 0
                or packet["info"]["spatial.digit-band"]["digits"] != expected_digits
            ):
                raise ValueError("two-tick reverse/add window differs")
            active = enabled and native
            if calls != {
                "native": native_entries if active else 0,
                "forward": first_steps if active else scalar_steps,
            }:
                raise ValueError(f"two-tick reverse/add source work differs: {calls}")
            answers.append(packet)
            selected_records.append(
                {"seed": seed, "tick": 2, "enabled": enabled, "calls": calls}
            )
        if answers[0] != answers[1]:
            raise ValueError("two-tick reverse/add fallback changed result")
    for seed, start, count, digits, scalar_steps, native_entries in (
        ("1/983", 1, 8, [7, 0, 8, 3, 1, 4, 5, 8], 1972, 1),
        ("1/983", 2**40 + 17, 8, [9, 5, 5, 4, 4, 0, 4, 6], 1972, 1),
        ("6/19", 2**40 + 17, 8, [6, 0, 8, 9, 8, 7, 1, 6], 44, 2),
        ("203/15873", 2**40 + 17, 6, [0] * 6, 12, 1),
    ):
        answers = []
        for enabled in (False, True):
            if enabled:
                os.environ[_FLAG] = "1"
            else:
                os.environ.pop(_FLAG, None)
            status, packet, calls = request(
                [
                    "reverse-add",
                    "--seed",
                    seed,
                    "--nth",
                    "2",
                    "--spatial-band-start",
                    str(start),
                    "--spatial-band-count",
                    str(count),
                    "--max-state-bits",
                    "8192",
                    "--format",
                    "json",
                ]
            )
            if status != 0 or packet["info"]["spatial.digit-band"]["digits"] != digits:
                raise ValueError("paired reverse/add window differs")
            expected_calls = (
                {"native": native_entries, "forward": 0}
                if enabled and native
                else {"native": 0, "forward": scalar_steps}
            )
            if calls != expected_calls:
                raise ValueError(f"paired reverse/add source work differs: {calls}")
            answers.append(packet)
            selected_records.append(
                {
                    "seed": seed,
                    "start": start,
                    "tick": 2,
                    "enabled": enabled,
                    "calls": calls,
                }
            )
        if answers[0] != answers[1]:
            raise ValueError("paired reverse/add fallback changed result")
    os.environ[_FLAG] = "1"
    status, packet, calls = request(
        [
            "reverse-add",
            "--seed",
            "1/11",
            "--nth",
            "1",
            "--spatial-band-start",
            "1",
            "--spatial-band-count",
            "1",
            "--max-state-bits",
            "7",
            "--format",
            "json",
        ]
    )
    if status != 2 or calls != {"native": 0, "forward": 1}:
        raise ValueError(f"reverse/add budget refusal differed: {calls}")
    if packet["status"] != "budget_exhausted":
        raise ValueError("reverse/add budget refusal status differed")
    os.environ[_FLAG] = "1"
    source = Fraction(3, 11)
    start, count, radix = 2**40 + 17, 24, 10
    bound = backward_radix_work_bound(count, start, source.denominator)
    calls = {"native": 0, "forward": 0}

    sys.setprofile(trace_source(calls))
    try:
        band = checked_backward_band(source, radix, start, count, max_work=bound)
    finally:
        sys.setprofile(None)
    if calls != {"native": int(native), "forward": 0}:
        raise ValueError("far backward band traversed its source period")
    if native:
        if band is None or band.digit_steps != count or band.power_products != 43:
            raise ValueError("far backward band did not use bounded jump work")
        forward = (
            source.numerator
            * pow(radix, start, source.denominator)
            % source.denominator
        )
        if (
            forward * band.initial_remainder % source.denominator
            != source.numerator**2 % source.denominator
        ):
            raise ValueError("far backward source seam differs")
        state = band.initial_remainder
        for digit in band.digits:
            prior = state * pow(radix, -1, source.denominator) % source.denominator
            if radix * prior != state + digit * source.denominator:
                raise ValueError("far backward ordered digit differs")
            state = prior
        if state != band.final_remainder:
            raise ValueError("far backward final seam differs")
        zero = checked_backward_band(Fraction(10, 13), 10, 0, 6, max_work=100_000)
        if zero is None or zero.digits != (0, 3, 2, 9, 6, 7):
            raise ValueError("leading-zero reverse period differs")
    elif band is not None:
        raise ValueError("pure wheel unexpectedly produced a native band")
    calls["native"] = 0
    sys.setprofile(trace_source(calls))
    try:
        refused = checked_backward_band(source, radix, start, count, max_work=bound - 1)
        noncoprime = checked_backward_band(Fraction(1, 6), 10, 0, 8, max_work=100_000)
        integer = checked_backward_band(Fraction(2), 10, 0, 8, max_work=100_000)
    finally:
        sys.setprofile(None)
    if any(item is not None for item in (refused, noncoprime, integer)) or calls != {
        "native": 0,
        "forward": 0,
    }:
        raise ValueError("unfunded backward band entered native code")
    print(
        json.dumps(
            {
                "mode": mode,
                "cases": records,
                "signed_binary_calls": signed_hits,
                "selected_cases": selected_records,
                "far_jump_calls": int(native),
                "far_jump_products": 43 if native else 0,
            },
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
