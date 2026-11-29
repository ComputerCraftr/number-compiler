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
        assert _run(seed) == expected
        assert [call.args[3] for call in calls.call_args_list] == [256, 2]
        assert calls.call_args_list[1].args[0] != calls.call_args_list[0].args[0]
        assert calls.call_args_list[1].args[1] != calls.call_args_list[0].args[1]
        before = calls.call_count
        assert _run("73")[0] == 0
        assert calls.call_count == before


if __name__ == "__main__":
    main()
