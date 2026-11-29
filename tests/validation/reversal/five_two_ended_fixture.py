"""Run the installed 5rev10 port consumer with exact source checkpoints."""

from __future__ import annotations

import json
import os
from contextlib import redirect_stderr, redirect_stdout
from importlib.metadata import distribution
from io import StringIO
from typing import cast
from unittest.mock import patch

from number_compiler.api.cli_context import QueryContext
from number_compiler.api.cli_requests import parse_request
from number_compiler.api.number_api import NumberCompiler
from number_compiler.kernels import reflected_multiply_module
from number_compiler.sequences.five_reverse.term import FiveReverseTerm


def literal(value: int, steps: int) -> int:
    for _ in range(steps):
        value = 5 * int(str(value)[::-1])
    return value


def main() -> None:
    (entry,) = distribution("number-compiler").entry_points.select(
        group="console_scripts", name="number-compiler"
    )
    run = entry.load()
    native = reflected_multiply_module()
    assert native is not None
    original = native.advance_decimal_edges
    work: list[tuple[int, int]] = []

    def traced(
        high: bytes, low: bytes, width: int, ticks: int, multiplier: int, maximum: int
    ) -> tuple[bytes | None, bytes | None, int, int]:
        result = cast(
            tuple[bytes | None, bytes | None, int, int],
            original(high, low, width, ticks, multiplier, maximum),
        )
        work.append((ticks, result[3]))
        return result

    def forbidden(_self: FiveReverseTerm) -> int:
        raise AssertionError("edge consumer opened the complete endpoint")

    seed = int("31415926" * 90)
    arguments = [
        "5rev10",
        "--seed",
        str(seed),
        "--nth",
        "32",
        "--max-steps",
        "128",
        "--max-state-bits",
        "4096",
        "--no-value",
        "--info",
        "temporal.matrix",
        "--temporal-matrix-kind",
        "source-transfer",
        "--temporal-matrix-steps",
        "16",
        "--format",
        "json",
    ]
    os.environ["NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS"] = "1"
    with (
        patch.object(native, "advance_decimal_edges", traced),
        patch.object(FiveReverseTerm, "_endpoint_value", forbidden),
        redirect_stdout(StringIO()) as output,
    ):
        assert run(arguments) == 0
    packet = json.loads(output.getvalue())
    value = packet["info"]["temporal.matrix"]
    for field, actual in (
        ("initial_port", literal(seed, 32)),
        ("terminal_port", literal(seed, 48)),
    ):
        text = str(actual)
        assert value[field] == {
            "decimal_width": len(text),
            "high_digits": list(map(int, text[:3])),
            "low_digits": list(map(int, str(actual % 1000)[::-1])),
            "residue45": actual % 45,
        }
    assert [ticks for ticks, _ in work] == [32, 16]

    compiler = NumberCompiler()
    with (
        patch.object(native, "advance_decimal_edges", traced),
        patch.object(FiveReverseTerm, "_endpoint_value", forbidden),
    ):
        for amount in (16, 16, 17):
            argv = arguments.copy()
            argv[argv.index("--temporal-matrix-steps") + 1] = str(amount)
            request = parse_request(argv)
            assert request is not None
            with QueryContext(request, compiler) as context:
                observed = context.information()["temporal.matrix"]
                text = str(literal(seed, 32 + amount))
                terminal = observed["terminal_port"]
                assert isinstance(terminal, dict)
                assert terminal["high_digits"] == list(map(int, text[:3]))
                assert terminal["low_digits"] == list(
                    map(int, str(int(text) % 1000)[::-1])
                )
                original_digits = str(literal(seed, 32))
                before = len(work)
                for position in (
                    0,
                    1,
                    2,
                    len(original_digits) - 3,
                    len(original_digits) - 1,
                    len(original_digits),
                ):
                    expected = (
                        int(original_digits[-1 - position])
                        if position < len(original_digits)
                        else 0
                    )
                    assert context.term.digit(position) == expected
                assert len(work) == before
    assert [ticks for ticks, _ in work] == [32, 16, 32, 16, 1]
    compiler.clear_powered_cache()

    canonical_arguments = arguments.copy()
    canonical_arguments[canonical_arguments.index("--nth") + 1] = "33"
    canonical_arguments[canonical_arguments.index("--temporal-matrix-steps") + 1] = "17"
    with (
        patch.object(native, "advance_decimal_edges", traced),
        patch.object(FiveReverseTerm, "_endpoint_value", forbidden),
        redirect_stdout(StringIO()) as output,
    ):
        assert run(canonical_arguments) == 0
    canonical = json.loads(output.getvalue())["info"]["temporal.matrix"]
    assert canonical["initial_port"]["low_digits"] == [5, 6]
    assert canonical["terminal_port"]["low_digits"] == [5, 6]
    assert [ticks for ticks, _ in work][-2:] == [33, 17]

    natural = literal(196, 4096)
    natural_arguments = arguments.copy()
    natural_arguments[natural_arguments.index("--seed") + 1] = str(natural)
    with (
        patch.object(native, "advance_decimal_edges", traced),
        patch.object(FiveReverseTerm, "_endpoint_value", forbidden),
        redirect_stdout(StringIO()) as output,
    ):
        assert run(natural_arguments) == 0
    natural_packet = json.loads(output.getvalue())["info"]["temporal.matrix"]
    natural_target = str(literal(natural, 48))
    assert natural_packet["terminal_port"]["decimal_width"] == len(natural_target)
    assert natural_packet["terminal_port"]["high_digits"] == list(
        map(int, natural_target[:3])
    )
    assert natural_packet["terminal_port"]["low_digits"] == list(
        map(int, str(int(natural_target) % 1000)[::-1])
    )
    assert [ticks for ticks, _ in work][-2:] == [32, 16]

    for control in ("short", "tight"):
        selected = arguments.copy()
        if control == "short":
            selected[selected.index("--seed") + 1] = "196"
        else:
            selected[selected.index("--max-state-bits") + 1] = str(seed.bit_length())
        before = len(work)
        os.environ["NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS"] = "1"
        with (
            patch.object(native, "advance_decimal_edges", traced),
            redirect_stdout(StringIO()) as output,
            redirect_stderr(StringIO()) as error,
        ):
            status = run(selected)
        assert len(work) == before
        controlled = (status, output.getvalue(), error.getvalue())
        os.environ["NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS"] = "0"
        with (
            redirect_stdout(StringIO()) as output,
            redirect_stderr(StringIO()) as error,
        ):
            status = run(selected)
        assert (status, output.getvalue(), error.getvalue()) == controlled

    os.environ["NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS"] = "0"
    with redirect_stdout(StringIO()) as output:
        assert run(arguments) == 0
    assert json.loads(output.getvalue()) == packet
    print(json.dumps({"native_calls": work, "distinct_source": len(str(seed))}))


if __name__ == "__main__":
    main()
