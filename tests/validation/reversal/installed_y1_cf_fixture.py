"""Installed finite Y1 ordinary-CF source and refusal controls."""

from __future__ import annotations

import json
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from typing import Any
from unittest.mock import patch

from number_compiler.api.cli import main


def run(n: int, count: int, *extra: str) -> tuple[int, dict[str, Any]]:
    output = StringIO()
    with redirect_stdout(output), redirect_stderr(StringIO()):
        status = main(
            [
                "2rev10",
                "--seed",
                "sqrt(8)",
                "--nth",
                "2",
                "--format",
                "json",
                "--info",
                "arithmetic.continued-fraction",
                "--continued-fraction-source-digits",
                str(n),
                "--continued-fraction-coefficients",
                str(count),
                *extra,
            ],
            shared_cache=False,
        )
    return status, json.loads(output.getvalue())


def main_fixture() -> None:
    status8, p8 = run(8, 9)
    status9, p9 = run(9, 9)
    a = p8["info"]["arithmetic.continued-fraction"]
    b = p9["info"]["arithmetic.continued-fraction"]
    assert status8 == 3 and not a["complete"] and len(a["coefficients"]) == 8
    assert (
        status9 == 0 and b["complete"] and b["coefficients"] == [*a["coefficients"], 39]
    )
    with patch(
        "number_compiler.sequences.double_reverse.y1_continued_fraction.isqrt"
    ) as source:
        assert run(9, 9, "--continued-fraction-max-source-digits", "8")[0] != 0
        assert run(9, 9, "--continued-fraction-max-coefficients", "8")[0] != 0
        assert run(9, 0)[0] == 0
        source.assert_not_called()
    with redirect_stdout(StringIO()), redirect_stderr(StringIO()):
        try:
            main(
                [
                    "2rev10",
                    "--seed",
                    "sqrt(8)",
                    "--nth",
                    "2",
                    "--info",
                    "arithmetic.continued-fraction",
                    "--continued-fraction-source-digits",
                    "9",
                    "--continued-fraction-coefficients",
                    "9",
                    "--trace",
                ],
                shared_cache=False,
            )
        except SystemExit as exc:
            assert exc.code != 0
        else:
            raise AssertionError("trace unexpectedly accepted")
    print(json.dumps({"n8": status8, "n9": status9, "checked": len(b["coefficients"])}))


if __name__ == "__main__":
    main_fixture()
