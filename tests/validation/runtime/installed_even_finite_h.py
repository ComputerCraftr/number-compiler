"""Check an actually installed experimental H route, including fallback."""

import contextlib
import importlib
import importlib.util
import io
import json
import os
import sys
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
    print(json.dumps({"mode": mode, "native_hits": total_hits, "families": 3}))


if __name__ == "__main__":
    main()
