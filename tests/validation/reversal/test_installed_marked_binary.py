"""Installed marked binary windows preserve source and spatial coordinates."""

import json
from fractions import Fraction
from math import isqrt
from pathlib import Path
from typing import Literal

import pytest

from tests.support.installed_wheel_fixture import (
    installed_interpreter,
    run_installed_console,
)

pytestmark = pytest.mark.validation


def _source_bounds(seed: str) -> tuple[Fraction, Fraction]:
    if seed in ("3/2", "5/4"):
        return Fraction(seed), Fraction(seed)
    scale = 1 << 256
    radicand = 2 if seed == "sqrt(2)" else 5
    root = isqrt(radicand * scale * scale)
    lower, upper = Fraction(root, scale), Fraction(root + 1, scale)
    return (lower, upper) if seed == "sqrt(2)" else ((1 + lower) / 2, (1 + upper) / 2)


def _expected(
    seed: str,
    coefficient: int,
    offset: int,
    start: int,
    count: int,
    denominator: int = 1,
) -> list[int]:
    lower, upper = _source_bounds(seed)
    endpoints = (
        (coefficient * lower + offset) / denominator,
        (coefficient * upper + offset) / denominator,
    )
    lo, hi = min(endpoints), max(endpoints)
    result: list[int] = []
    for position in range(start, start + count):
        scale = Fraction(2**position) if position >= 0 else Fraction(1, 2**-position)
        a, b = (lo * scale).__floor__(), (hi * scale).__floor__()
        assert a == b
        result.append(a % 2)
    return result


@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("source", ("zero_padded", "complement_reflected"))
@pytest.mark.parametrize("seed", ("sqrt(2)", "phi", "3/2"))
@pytest.mark.parametrize("tick", (0, 1, 2))
def test_installed_marked_binary_windows(
    mode: Literal["native", "pure"], source: str, seed: str, tick: int, tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    common = (
        "reverse-add",
        "--base",
        "2",
        "--seed",
        seed,
        "--backward-source",
        source,
        "--nth",
        str(tick),
        "--format",
        "json",
        "--info",
        "spatial.digit-band",
        "--no-value",
    )
    actions = {
        "zero_padded": ((1, 0), (1, 0), (2, -1)),
        "complement_reflected": ((1, 0), (-1, 4), (3, 0)),
    }
    coefficient, offset = actions[source][tick]

    def read(start: int, count: int) -> dict[str, object]:
        result = run_installed_console(
            python,
            tmp_path,
            *common,
            "--spatial-band-start",
            str(start),
            "--spatial-band-count",
            str(count),
        )
        band: dict[str, object] = json.loads(result.stdout)["info"][
            "spatial.digit-band"
        ]
        return band

    for start, count in ((-2, 16), (0, 8), (-1, 4), (80, 12), (84, 4)):
        band = read(start, count)
        assert band["start"] == start
        assert band["backward_source"] == source
        assert band["source"] == seed
        assert band["tick"] == tick
        assert band["coefficient"] == coefficient and band["offset"] == offset
        assert band["digits"] == _expected(seed, coefficient, offset, start, count)
    default = json.loads(run_installed_console(python, tmp_path, *common).stdout)[
        "info"
    ]["spatial.digit-band"]
    assert default["start"] == -2
    assert default["digits"] == _expected(seed, coefficient, offset, -2, 19)


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_marked_binary_refuses_invalid_guards(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    common = ("reverse-add", "--base", "2", "--seed", "sqrt(2)", "--nth", "1")
    for bad in (
        ("--backward-source", "unknown"),
        ("--backward-source", "inverse_residue"),
        ("--backward-source", "zero_padded", "--spatial-band-count", "0"),
        ("--backward-source", "zero_padded", "--spatial-band-start", "3"),
    ):
        result = run_installed_console(python, tmp_path, *common, *bad, expected=2)
        assert "Traceback" not in result.stderr


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_rational_seed_without_marked_source(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    result = run_installed_console(
        python,
        tmp_path,
        "reverse-add",
        "--base",
        "2",
        "--seed",
        "3/2",
        "--nth",
        "0",
        "--spatial-band-start",
        "-2",
        "--spatial-band-count",
        "16",
        "--info",
        "spatial.digit-band",
        "--no-value",
        "--format",
        "json",
    )
    band = json.loads(result.stdout)["info"]["spatial.digit-band"]
    assert band["digits"] == _expected("3/2", 1, 0, -2, 16)


@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize(
    "seed,coefficient,offset,denominator",
    (
        ("5/4", 5, -3, 2),
        ("sqrt(2)", 5, -3, 2),
        ("3/2", 3, 0, 1),
        ("phi", 3, 0, 1),
    ),
)
def test_installed_zero_padded_third_tick(
    mode: Literal["native", "pure"],
    seed: str,
    coefficient: int,
    offset: int,
    denominator: int,
    tmp_path: Path,
) -> None:
    python = installed_interpreter(mode)
    common = (
        "reverse-add",
        "--base",
        "2",
        "--seed",
        seed,
        "--nth",
        "3",
        "--backward-source",
        "zero_padded",
        "--format",
        "json",
        "--info",
        "spatial.digit-band",
        "--no-value",
    )
    for start, count in ((-2, 16), (0, 8), (80, 12)):
        result = run_installed_console(
            python,
            tmp_path,
            *common,
            "--spatial-band-start",
            str(start),
            "--spatial-band-count",
            str(count),
        )
        band = json.loads(result.stdout)["info"]["spatial.digit-band"]
        assert band["source"] == seed and band["backward_source"] == "zero_padded"
        assert band["tick"] == 3 and band["start"] == start
        assert band["coefficient"] == coefficient and band["offset"] == offset
        assert band.get("denominator", 1) == denominator
        assert band["digits"] == _expected(
            seed, coefficient, offset, start, count, denominator
        )


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_marked_clock_limits(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    for source, tick in (("zero_padded", "4"), ("complement_reflected", "3")):
        result = run_installed_console(
            python,
            tmp_path,
            "reverse-add",
            "--base",
            "2",
            "--seed",
            "3/2",
            "--nth",
            tick,
            "--backward-source",
            source,
            "--spatial-band-start",
            "0",
            "--spatial-band-count",
            "8",
            expected=2,
        )
        assert "Traceback" not in result.stderr
