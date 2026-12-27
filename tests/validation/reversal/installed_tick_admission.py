"""Trace the installed CLI at the noninteger tick admission boundary."""

import json
import sys
from collections import Counter
from contextlib import redirect_stderr, redirect_stdout
from importlib.metadata import distribution
from io import StringIO
from pathlib import Path
from types import FrameType

import number_compiler
from number_compiler.api.number_api import NumberCompiler
from number_compiler.kernels import reverse_quotients_module

_EARLY_WORK = {
    "_marked_band",
    "real_default_window",
    "whole_bound",
    "source_bits",
    "estimate_source_work",
    "certified_scaled_floor",
    "pi_scaled_floor",
    "_root_decimal_floor",
    "root_even_band",
    "fixed_marker_band",
    "high_support",
    "estimate_root_work",
    "exact_root",
    "bounded_index",
}


def main() -> None:
    if (
        not Path(number_compiler.__file__)
        .resolve()
        .is_relative_to(Path(sys.prefix).resolve())
    ):
        raise AssertionError("CLI is not installed under the selected interpreter")
    if (reverse_quotients_module() is not None) != (sys.argv[1] == "native"):
        raise AssertionError("unexpected installed kernel inventory")
    (entry,) = distribution("number-compiler").entry_points.select(
        group="console_scripts", name="number-compiler"
    )
    cli = entry.load()
    calls: Counter[str] = Counter()

    def profile(frame: FrameType, event: str, function: object) -> None:
        if event == "call":
            code = frame.f_code
            if code is NumberCompiler.__init__.__code__:
                calls["compiler"] += 1
            elif code.co_name in _EARLY_WORK and frame.f_globals.get(
                "__name__", ""
            ).startswith("number_compiler."):
                calls[code.co_name] += 1
        elif event == "c_call":
            module = getattr(function, "__module__", None)
            if isinstance(module, str) and module.startswith(
                "number_compiler.kernels."
            ):
                calls["native"] += 1

    def query(family: str, seed: str, *options: str, nth: str = "3") -> tuple[int, str]:
        args = [family, "--seed", seed, "--nth", nth, "--format", "json", *options]
        output, error = StringIO(), StringIO()
        calls.clear()
        with redirect_stdout(output), redirect_stderr(error):
            sys.setprofile(profile)
            try:
                status = cli(args)
            except SystemExit as exc:
                if exc.code != 2:
                    raise
                status = 2
            finally:
                sys.setprofile(None)
        return status, output.getvalue() or error.getvalue()

    explicit = ("--spatial-band-start", "0", "--spatial-band-count", "8")
    for family in (
        "2rev10",
        "5rev10",
        "2rev6",
        "3rev6",
        "2rev14",
        "xor2rev8",
        "xor3rev8",
    ):
        for seed in ("1/7", "sqrt(2)", "sqrt(1/49)", "phi", "120+pi", "120+e"):
            for flags in ((), explicit):
                status, text = query(family, seed, *flags)
                if (
                    status != 2
                    or ("two ticks" if family.startswith("xor") else "even") not in text
                ):
                    raise AssertionError((family, seed, flags, status, text))
                allowed = {"bounded_index"}
                if seed == "sqrt(2)":
                    allowed.update(("exact_root", "estimate_root_work"))
                if (
                    set(calls) - allowed
                    or calls["bounded_index"] != 1
                    or calls["exact_root"] > 1
                ):
                    raise AssertionError((family, seed, flags, calls))
        for bad, options, reason in (
            ("3", ("--max-index-bits", "1"), "max-index-bits"),
            ("bad", (), "ASCII integer"),
        ):
            status, text = query(family, "sqrt(2)", *options, nth=bad)
            if status != 2 or reason not in text or set(calls) - {"bounded_index"}:
                raise AssertionError((family, bad, text, calls))
        status, answer = query(family, "2")
        if status or not calls["compiler"]:
            raise AssertionError((family, answer, calls))
        status, root = query(family, "sqrt(4)")
        if status or json.loads(answer)["value"] != json.loads(root)["value"]:
            raise AssertionError((family, answer, root))
    for base in ("6", "8", "10", "12", "14"):
        status, rational = query("reverse-add", "1/7", "--base", base)
        root_status, root = query("reverse-add", "sqrt(1/49)", "--base", base)
        if (
            status
            or root_status
            or json.loads(rational)["value"] != json.loads(root)["value"]
        ):
            raise AssertionError((base, rational, root))


if __name__ == "__main__":
    main()
