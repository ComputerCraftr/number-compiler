"""Exercise installed OEIS routes against rows provided by the wheel verifier."""

import contextlib
import io
import json
import sys

from number_compiler.api.cli import main


def invoke(arguments: list[str]) -> tuple[int | str | None, str, str]:
    stdout = io.StringIO()
    stderr = io.StringIO()
    status: int | str | None
    try:
        with contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(stderr):
            status = main(arguments)
    except SystemExit as error:
        status = error.code
    return status, stdout.getvalue(), stderr.getvalue()


def check_mixed_collatz_first_hit() -> None:
    seed = (1 << 160) + 48_233_076_155_686_138_603
    value = seed
    for tick in range(4096):
        if value == 1:
            expected = tick
            break
        value = 3 * value + 1 if value & 1 else value // 2
    else:
        raise AssertionError("the independent first-hit control exhausted its bound")
    args = ["A006577", "--nth", str(seed), "--info", "metrics", "--format", "json"]
    status, stdout, stderr = invoke(args)
    assert status == 0 and not stderr, (status, stdout, stderr)
    packet = json.loads(stdout)
    assert int(packet["value"]) == expected == 1494
    work = packet["info"]["metrics"]["source_work"]
    assert work["collatz_mixed_clock_admitted_macros"] == 1
    assert work["collatz_first_hit_physical_ticks"] == expected


def check() -> None:
    cases = json.load(sys.stdin)
    for sequence, rows in cases.items():
        index_unit = "comma_fork_index" if sequence == "A400003" else "oeis_index"
        for index, expected in rows:
            command = [sequence.lower(), "--nth", str(index), "--format", "json"]
            status, stdout, stderr = invoke(command)
            assert status == 0, (command, status, stderr)
            packet = json.loads(stdout)
            assert packet["family"].lower() == sequence.lower(), (command, packet)
            assert packet["index"] == index, (command, packet)
            assert packet["index_unit"] == index_unit, (command, packet)
            assert int(packet["value"]) == expected, (command, packet)
        command = [sequence.upper(), "--nth", str(rows[0][0]), "--info", "metrics"]
        status, stdout, stderr = invoke(command)
        assert status == 0 and int(stdout) == rows[0][1], (command, stdout, stderr)
        metrics = json.loads(stderr)["metrics"]
        assert metrics["family"] == sequence.lower()
        assert metrics["index"] == rows[0][0] and metrics["index_unit"] == index_unit

    check_mixed_collatz_first_hit()

    status, stdout, stderr = invoke(["a008884", "--nth", "112"])
    assert status == 0 and int(stdout) == 4, (status, stdout, stderr)

    matching = (
        (["a006960", "--nth", "0", "--seed", "196", "--base", "10"], "196"),
        (["a008884", "--nth", "1", "--seed", "27", "--radix", "2"], "82"),
        (["a036447", "--nth", "4", "--output-base", "16"], "3d"),
        (["a006577", "--nth", "27", "--output-base", "16"], "6f"),
        (["A006577", "--nth", str(1 << 130)], "130"),
        (["a000351", "--nth", "3", "--max-output-bits", "7"], "125"),
        (["A000351", "--nth", "3", "--output-base", "16"], "7d"),
        (["a000351", "--nth", "256"], str(5**256)),
        (["comma", "--nth", "1"], "20"),
        (["comma-branches", "--nth", "315"], "0"),
    )
    for command, expected in matching:
        status, stdout, stderr = invoke(command)
        assert status == 0 and stdout.strip() == expected, (
            command,
            status,
            stdout,
            stderr,
        )

    failures = [
        ["a000040", "--nth", "0"],
        ["a367620", "--nth", "0"],
        ["a000225", "--nth", "-1"],
        ["a000225", "--nth", "10", "--max-output-bits", "3"],
        ["a000225", "--nth", "0", "--format", "symbolic"],
        ["a006577", "--nth", "0"],
        ["a006577", "--nth", "27", "--seed", "27"],
        ["a006577", "--nth", "27", "--max-output-bits", "6"],
        ["a000351", "--nth", "-1"],
        ["a000351", "--nth", "3", "--max-output-bits", "6"],
        ["a000351", "--nth", "3", "--info", "arithmetic.continued-fraction"],
        ["a036447", "--nth", "1", "--no-value"],
        ["a036447", "--nth", "1", "--seed", "2"],
        ["a045539", "--nth", "1", "--seed", "2"],
        ["a006960", "--nth", "1", "--seed", "197"],
        ["a006960", "--nth", "1", "--base", "2"],
        ["a008884", "--nth", "1", "--seed", "28"],
        ["a008884", "--nth", "1", "--radix", "3"],
        ["a000040", "--nth", "1", "--start", "3"],
        ["a036447", "--nth", "1", "--info", "temporal.matrix"],
        ["a000720", "--nth", "1", "--info", "number-theory.primality"],
        ["a000043", "--nth", "1"],
        ["a065318", "--nth", "1"],
        ["a999999", "--nth", "1"],
        ["a399179", "--nth", "1"],
    ]
    for command in failures:
        status, stdout, stderr = invoke(command)
        assert status == 2 and not stdout, (command, status, stdout, stderr)
    print(
        json.dumps(
            {
                "sequences": len(cases),
                "rows": sum(map(len, cases.values())),
                "rejections": len(failures),
            }
        )
    )


if __name__ == "__main__":
    check()
