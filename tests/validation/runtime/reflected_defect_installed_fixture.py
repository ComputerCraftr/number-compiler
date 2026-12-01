"""Exercise the source-issued 2rev10 defect edge through an installed CLI."""

import contextlib
import io
import json
import os
from random import Random

from number_compiler.api.cli import main


def _source(half: int) -> str:
    rng = Random(71)
    word = "".join(
        rng.choice(("029703297", "029702967")) for _ in range(2 * (half + 8))
    )
    digits = word[::-1]
    cells = [int(digits[i]) + 10 * int(digits[i + 1]) for i in range(0, len(digits), 2)]
    defect = 2 * half + 4
    cells[defect] = (cells[defect] + 13) % 100
    return "17" + "".join(f"{cell:02d}" for cell in reversed(cells)) + "68"


def _read(seed: str, half: int, position: int) -> tuple[int, dict[str, int]]:
    stdout, stderr = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(stderr):
        status = main(
            [
                "2rev10",
                "--seed",
                seed,
                "--nth",
                str(2 * half),
                "--no-value",
                "--info",
                "spatial.stencil",
                "--spatial-stencil-position",
                str(position),
                "--info",
                "metrics",
                "--format",
                "json",
            ],
            shared_cache=False,
        )
    assert status == 0 and not stderr.getvalue(), stderr.getvalue()
    packet = json.loads(stdout.getvalue())
    stencil = packet["info"]["spatial.stencil"]
    work = dict(
        packet["info"]["metrics"]["execution_metrics"]["construction"].get(
            "reflected_strip_work", ()
        )
    )
    return stencil["digit"], work


def check() -> None:
    os.environ["NUMBER_COMPILER_ENABLE_REFLECTED_DEFECT"] = "1"
    half = 16
    source = _source(half)
    value = int(source)
    for _ in range(2 * half):
        value = 2 * int(str(value)[::-1])
    expected = str(value)
    position = 3 * half + 10 + half // 2
    digit, work = _read(source, half, position)
    assert digit == int(expected[-position - 1])
    assert work["defect_hits"] == work["defect_admissions"] == 1
    assert work["defect_kernel_transitions"] == 1000
    assert work["defect_local_checks"] > 0
    assert work["defect_interval_visits"] > 0
    off_edge, fallback_work = _read(source, half, position + 3)
    assert off_edge == int(expected[-position - 4])
    assert "defect_hits" not in fallback_work

    corrupted = source[:60] + "5555" + source[64:]
    value = int(corrupted)
    for _ in range(2 * half):
        value = 2 * int(str(value)[::-1])
    other, rejected_work = _read(corrupted, half, position)
    assert other == int(str(value)[-position - 1])
    assert "defect_hits" not in rejected_work
    print("installed reflected defect edge and fallback passed")


if __name__ == "__main__":
    check()
