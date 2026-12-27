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
from number_compiler.api.cli_oeis import OEIS_COMMANDS
from number_compiler.api.family_registry import CAPABILITIES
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
    "resolve_scalar_value_adapter",
    "resolve_projection_adapter",
    "_prime_count",
    "first_collatz_one",
    "pow5_row_digits",
    "bounded_step",
    "boundary_steps",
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
            if frame.f_globals.get("__name__", "").startswith(
                ("number_compiler.api.projections.", "number_compiler.sequences.")
            ):
                calls["family"] += 1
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

    def query(
        family: str, seed: str | None, *options: str, nth: str = "3"
    ) -> tuple[int, str]:
        args = [family, "--nth", nth, "--format", "json", *options]
        if seed is not None:
            args.extend(("--seed", seed))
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

    multiply = ("2rev10", "5rev10", "2rev6", "3rev6", "2rev14")
    xor = ("xor2rev8", "xor3rev8")
    seeded = {*multiply, *xor, "reverse-add", "collatz"}
    registered = {family.value for family in CAPABILITIES} | set(OEIS_COMMANDS)
    for family in sorted(registered):
        seed = "123" if family in seeded else None
        status, text = query(family, seed, nth="-1")
        if status != 2 or set(calls) - {"bounded_index"}:
            raise AssertionError((family, text, calls))
        if family in ("a400003", "a036447", "a045539"):
            # Branch labels and quotient outputs have different magnitudes.
            continue
        flag = "--max-state-bits" if family in xor else "--max-output-bits"
        for budget in (
            (flag, "--max-state-bits", "--max-steps") if family in multiply else (flag,)
        ):
            status, text = query(
                family, seed, budget, "1", nth="3" if family == "a008884" else "5"
            )
            if (
                status != 2
                or budget not in text
                or json.loads(text)["status"] != "budget_exhausted"
                or set(calls) - {"bounded_index"}
            ):
                raise AssertionError((family, budget, text, calls))
    for family, seed, nth, expected in (
        ("2rev10", "1000", "1", 2),
        ("5rev10", "1000", "1", 5),
        ("3rev6", "36", "1", 3),
        ("2rev6", "0", "3", 0),
        ("2rev14", "14", "1", 2),
        ("collatz", "32", "5", 1),
        ("comma", None, "1", 20),
        ("a400003", None, "5", 1),
        ("a000720", None, "2", 1),
        ("a000351", None, "1", 5),
        ("a006577", None, "4", 2),
        ("a036447", None, "0", 1),
        ("a045539", None, "0", 1),
        ("rule60", None, "3", 15),
        ("rule90", None, "3", 85),
    ):
        status, text = query(
            family,
            seed,
            "--max-output-bits",
            str(max(1, expected.bit_length())),
            nth=nth,
        )
        if status or json.loads(text)["value"] != str(expected):
            raise AssertionError((family, expected, text))

    explicit = ("--spatial-band-start", "0", "--spatial-band-count", "8")
    for family in (*multiply, *xor):
        for seed in ("1/7", "sqrt(2)", "sqrt(1/49)", "phi", "120+pi", "120+e"):
            for flags in ((), explicit):
                status, text = query(family, seed, *flags)
                if (
                    status != 2
                    or ("two ticks" if family.startswith("xor") else "even") not in text
                ):
                    raise AssertionError((family, seed, flags, status, text))
                allowed = {"bounded_index", "family"}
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
            if (
                status != 2
                or reason not in text
                or set(calls) - {"bounded_index", "family"}
            ):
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
