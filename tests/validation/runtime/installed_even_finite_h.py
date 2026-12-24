"""Check an actually installed experimental H route, including fallback."""

import contextlib
import importlib
import importlib.util
import io
import json
import os
import platform
import sys
from fractions import Fraction
from pathlib import Path

from number_compiler.api.cli import main as cli


def main() -> None:
    if len(sys.argv) != 2 or sys.argv[1] not in {"native", "pure"}:
        raise ValueError("expected native or pure")
    mode = sys.argv[1]
    package = importlib.import_module("number_compiler")
    if not isinstance(package.__file__, str) or not Path(
        package.__file__
    ).resolve().is_relative_to(Path(sys.prefix).resolve()):
        raise RuntimeError("package is not installed in this environment")
    name = "number_compiler.kernels._reflected_multiply"
    spec = importlib.util.find_spec(name)
    if (spec is not None) != (mode == "native"):
        raise RuntimeError("native inventory differs from requested wheel")
    native = importlib.import_module(name) if spec else None
    if native is not None and (
        not isinstance(native.__file__, str)
        or not Path(native.__file__)
        .resolve()
        .is_relative_to(Path(sys.prefix).resolve())
    ):
        raise RuntimeError("native binding is not installed in this environment")
    total_hits = 0
    for family in ("2rev6", "3rev6", "2rev14"):
        results: list[object] = []
        for enabled in (False, True):
            if enabled:
                os.environ["NUMBER_COMPILER_EXPERIMENTAL_EVEN_H"] = "1"
            else:
                os.environ.pop("NUMBER_COMPILER_EXPERIMENTAL_EVEN_H", None)
            hits: list[int] = []

            def profile(
                _frame: object, event: str, arg: object, seen: list[int] = hits
            ) -> None:
                if (
                    native is not None
                    and event == "c_call"
                    and arg is native.finite_even_h_batch
                ):
                    seen.append(1)

            output = io.StringIO()
            sys.setprofile(profile)
            try:
                with contextlib.redirect_stdout(output):
                    status = cli(
                        [family, "--seed", "23", "--nth", "31", "--format", "json"],
                        shared_cache=False,
                    )
            finally:
                sys.setprofile(None)
            if status != 0:
                raise AssertionError(f"CLI request failed for {family}")
            results.append(json.loads(output.getvalue())["value"])
            expected = int(enabled and mode == "native")
            if len(hits) != expected:
                raise AssertionError(f"unexpected native H hit count: {len(hits)}")
            total_hits += len(hits)
        if results[0] != results[1]:
            raise AssertionError(f"native and fallback disagree for {family}")
    os.environ["NUMBER_COMPILER_EXPERIMENTAL_EVEN_H"] = "1"
    for extra in (("--max-steps", "2"), ("--max-state-bits", "2")):
        output, error = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(output), contextlib.redirect_stderr(error):
            status = cli(
                ["2rev6", "--seed", "1", "--nth", "3", *extra], shared_cache=False
            )
        if status != 2:
            raise AssertionError("budget refusal did not reach the actual CLI")
    output = io.StringIO()
    with contextlib.redirect_stdout(output):
        status = cli(["2rev6", "--seed", "0", "--nth", "3"], shared_cache=False)
    if status != 0 or output.getvalue().strip() != "0":
        raise AssertionError("zero-source fallback failed")

    def observed(args: list[str], enabled: bool | None) -> tuple[int, str, int]:
        if enabled is None:
            os.environ.pop("NUMBER_COMPILER_EXPERIMENTAL_EVEN_H", None)
        elif enabled:
            os.environ["NUMBER_COMPILER_EXPERIMENTAL_EVEN_H"] = "1"
        else:
            os.environ["NUMBER_COMPILER_EXPERIMENTAL_EVEN_H"] = "0"
        hits: list[int] = []

        def count(_frame: object, event: str, arg: object) -> None:
            if (
                native is not None
                and event == "c_call"
                and arg
                is (
                    native.finite_even_h_batch
                    if enabled
                    else native.finite_even_h_wide_batch
                )
            ):
                hits.append(1)

        output, error = io.StringIO(), io.StringIO()
        sys.setprofile(count)
        try:
            with contextlib.redirect_stdout(output), contextlib.redirect_stderr(error):
                status = cli(args, shared_cache=False)
        finally:
            sys.setprofile(None)
        return status, output.getvalue(), len(hits)

    for family, radix in (("2rev6", 6), ("3rev6", 6), ("2rev14", 14)):
        for tick in (30, 31):
            args = [family, "--seed", "23", "--nth", str(tick)]
            baseline = observed(args, False)
            actual = observed(args, True)
            if actual[:2] != baseline[:2] or actual[2] != int(
                mode == "native" and tick == 31
            ):
                raise AssertionError(
                    f"threshold mismatch {family} tick {tick}: {baseline} {actual}"
                )
        for seed, width in (
            (radix**64 + 2 * radix**2, 63),
            (radix**63 + 2, 64),
            (radix**64 + 2, 65),
        ):
            args = [family, "--seed", str(seed), "--nth", "31"]
            baseline = observed(args, False)
            actual = observed(args, True)
            if actual[:2] != baseline[:2] or actual[2] != int(
                mode == "native" and width <= 64
            ):
                raise AssertionError(
                    f"geometry mismatch {family} width {width}: {baseline} {actual}"
                )
    for family, cap in (("2rev6", 12), ("3rev6", 12), ("2rev14", 16)):
        args = [family, "--seed", "1", "--nth", "31", "--max-state-bits", str(cap)]
        baseline = observed(args, False)
        actual = observed(args, True)
        if (
            baseline[0] != 2
            or actual[:2] != baseline[:2]
            or actual[2] != int(mode == "native" and family != "3rev6")
        ):
            raise AssertionError(
                f"first refusal mismatch {family}: {baseline} {actual}"
            )
    for key in (
        "NUMBER_COMPILER_EXPERIMENTAL_EVEN_H_WIDE",
        "NUMBER_COMPILER_ENABLE_NATIVE_REVERSE",
    ):
        os.environ.pop(key, None)
    expected_hits = int(
        mode == "native"
        and sys.platform == "darwin"
        and platform.machine().lower() == "arm64"
    )
    automatic_hits = 0
    for family, radix in (("2rev6", 6), ("2rev14", 14)):
        source = radix**95 + 1
        args = [family, "--nth", "1024", "--max-state-bits", "16384", "--seed"]
        status, text, calls = observed([*args, str(source)], False)
        if status or calls:
            raise AssertionError("scalar control failed")
        for spelling, scale in (
            (str(source), 1),
            (f"{source}/{radix}", radix),
            (f"root(2,{source**2}/{radix**2})", radix),
        ):
            status, text2, calls = observed([*args, spelling], None)
            if (
                status
                or Fraction(text2.strip()) != Fraction(int(text), scale)
                or calls != expected_hits
            ):
                raise AssertionError(
                    (family, spelling, status, text2, calls, expected_hits)
                )
            automatic_hits += calls
    # Exercise the real installed CLI and count its source-linked phase route.
    from number_compiler.sequences.even_reverse import core, six_value

    for tick in (1585, 1586):
        literal = 1
        for _ in range(tick):
            source = literal
            reversed_value = 0
            while source:
                source, digit = divmod(source, 6)
                reversed_value = 6 * reversed_value + digit
            literal = 3 * reversed_value
        for cap in (4096, 4097, 4098):
            phase_calls: list[int] = []

            def phase_profile(
                frame: object, event: str, _arg: object, seen: list[int] = phase_calls
            ) -> None:
                if event == "call":
                    code = getattr(frame, "f_code", None)
                    if code is six_value.seed_one_value.__code__:
                        seen.append(1)
                    elif code is core.bounded_step.__code__:
                        seen.append(0)

            output, error = io.StringIO(), io.StringIO()
            sys.setprofile(phase_profile)
            try:
                with (
                    contextlib.redirect_stdout(output),
                    contextlib.redirect_stderr(error),
                ):
                    status = cli(
                        [
                            "3rev6",
                            "--seed",
                            "1",
                            "--nth",
                            str(tick),
                            "--max-state-bits",
                            str(cap),
                            "--format",
                            "json",
                        ],
                        shared_cache=False,
                    )
            finally:
                sys.setprofile(None)
            if phase_calls != [1] or status != int(literal.bit_length() > cap) * 2:
                raise AssertionError("seed-one route or cap mismatch")
            if status == 0 and int(json.loads(output.getvalue())["value"]) != literal:
                raise AssertionError("seed-one literal mismatch")
    for cap in (2, 3):
        output, error = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(output), contextlib.redirect_stderr(error):
            status = cli(
                ["3rev6", "--seed", "2", "--nth", "2", "--max-state-bits", str(cap)],
                shared_cache=False,
            )
        if status != (2 if cap == 2 else 0):
            raise AssertionError("intermediate cap refusal lost")
        if cap == 3 and output.getvalue().strip() != "3":
            raise AssertionError("seed-two result mismatch")
    print(
        json.dumps(
            {
                "mode": mode,
                "native_hits": total_hits,
                "families": 3,
                "automatic_hits": automatic_hits,
            }
        )
    )


if __name__ == "__main__":
    main()
