"""Exercise the installed 2rev10 bank on both sides of the same frontier."""

from __future__ import annotations

import json
import os
import sys
from contextlib import redirect_stdout
from io import StringIO
from unittest.mock import patch

from number_compiler.api.cli import main as cli
from number_compiler.kernels import reflected_multiply_module
from number_compiler.sequences.double_reverse.temporal_hashlife import (
    DoubleReverseTemporalHashlife,
)


def _literal(value: int, ticks: int) -> str:
    for _ in range(ticks):
        value = 2 * int(str(value)[::-1])
    return str(value)


def _run(seed: str, state_bits: int = 8192) -> tuple[int, dict[str, object]]:
    with redirect_stdout(StringIO()) as stream:
        code = cli(
            [
                "2rev10",
                "--seed",
                seed,
                "--nth",
                "256",
                "--max-steps",
                "258",
                "--max-state-bits",
                str(state_bits),
                "--no-value",
                "--info",
                "spatial.bank-window",
                "--format",
                "json",
            ]
        )
    return code, json.loads(stream.getvalue())


def main() -> None:
    seed = _literal(196, 3072)
    native = reflected_multiply_module()
    os.environ["NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS"] = "0"
    expected = _run(seed)
    assert expected[0] == 0
    info = expected[1]["info"]
    assert isinstance(info, dict)
    assert info["spatial.bank-window"]["pair_count"] == 16
    os.environ["NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS"] = "1"
    if sys.argv[1] == "pure":
        assert native is None and _run(seed) == expected
        return
    assert native is not None
    transition = native.advance_decimal_edges
    with patch.object(native, "advance_decimal_edges", wraps=transition) as calls:
        with patch.object(
            DoubleReverseTemporalHashlife,
            "pointed_window",
            side_effect=AssertionError("native edge request replayed pointed windows"),
        ):
            assert _run(seed) == expected
        assert calls.call_count > 0
        assert sum(call.args[3] for call in calls.call_args_list) == 258
        assert all(call.args[4] == 2 for call in calls.call_args_list)
        before = calls.call_count
        assert _run("73")[0] == 0
        assert calls.call_count == before


if __name__ == "__main__":
    main()
