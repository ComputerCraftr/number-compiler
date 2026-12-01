"""Compare installed branch queries to a caller-supplied independent table."""

import contextlib
import io
import json
import sys

from number_compiler.api.cli import main


def invoke(arguments: list[str]) -> tuple[int | str | None, str, str]:
    output = io.StringIO()
    error_output = io.StringIO()
    try:
        with (
            contextlib.redirect_stdout(output),
            contextlib.redirect_stderr(error_output),
        ):
            status: int | str | None = main(arguments)
    except SystemExit as error:
        status = error.code
    return status, output.getvalue(), error_output.getvalue()


def check() -> None:
    rows = json.load(sys.stdin)
    assert [row[0] for row in rows] == list(range(1, 315))
    assert all(bit in (0, 1) for _, bit in rows)
    assert rows[0] == [1, 0]
    for index, expected in rows:
        arguments = ["comma-branches", "--nth", str(index), "--format", "json"]
        status, output, error = invoke(arguments)
        assert status == 0, (arguments, status, error)
        result = json.loads(output)
        assert result["index"] == index
        assert int(result["value"]) == expected, (index, result, expected)

    huge = 10**100 + 23
    for index in (1, 2, 314, 315, 316, huge):
        expected = rows[(index - 1) % len(rows)][1]
        for command in ("comma-branches", "a400003", "A400003"):
            status, output, error = invoke([command, "--nth", str(index)])
            assert status == 0 and output.strip() == str(expected), (
                command,
                index,
                output,
                error,
            )

    for command in ("comma", "a367620", "A367620"):
        for index, expected in ((1, "20"), (20000, "1039404")):
            status, output, error = invoke([command, "--nth", str(index)])
            assert status == 0 and output.strip() == expected, (command, index, error)

    for command in ("comma-branches", "a400003", "A400003"):
        for index in ("0", "-1"):
            status, output, error = invoke([command, "--nth", index])
            assert status == 2 and not output, (command, index, status, output, error)
        for arguments in (
            ["--nth", "1", "--seed", "21"],
            ["--nth", "1", "--base", "2"],
            ["--nth", "1", "--max-comma-work", "0"],
        ):
            status, output, error = invoke([command, *arguments])
            assert status == 2 and not output, (
                command,
                arguments,
                status,
                output,
                error,
            )

    print(json.dumps({"rows": len(rows), "first": rows[0][1], "last": rows[-1][1]}))


if __name__ == "__main__":
    check()
