"""Source-checked two-tick interiors retain their physical boundary cones."""

from __future__ import annotations

import json
import os
import subprocess
from pathlib import Path

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import fixture_command

pytestmark = pytest.mark.validation


def _literal(seed: str, multiplier: int, ticks: int) -> str:
    value = int(seed)
    for _ in range(ticks):
        value = multiplier * int(str(value)[::-1])
    return str(value)


@pytest.mark.parametrize("multiplier", (2, 5))
@pytest.mark.parametrize("ticks", (128, 129))
def test_checked_relative_interior_and_mutated_halo(
    multiplier: int, ticks: int
) -> None:
    native = pytest.importorskip("number_compiler.kernels._reverse_quotients")
    motif = "0333329666667"
    if multiplier == 5:
        motif = motif[::-1]
    source = "17" + motif * 94 + "88"
    center = len(source) // 2
    mutant = source[:center] + "5" + source[center + 1 :]
    result, work = native.multiply(source, multiplier, ticks, 3)
    changed, changed_work = native.multiply(mutant, multiplier, ticks, 3)
    assert result == _literal(source, multiplier, ticks)
    assert changed == _literal(mutant, multiplier, ticks)
    assert work[0] < changed_work[0]
    assert work[2] == work[3] == 0


@pytest.mark.parametrize("prefix", (1, 137, 611))
def test_relative_return_is_found_after_nonmatching_prefix(prefix: int) -> None:
    native = pytest.importorskip("number_compiler.kernels._reverse_quotients")
    motif = "0333329666667"
    source = "17" + "5" * prefix + motif * 94 + "88"
    result, work = native.multiply(source, 2, 128, 3)
    assert result == _literal(source, 2, 128)
    assert work[0] < 14000


@pytest.mark.parametrize(
    ("multiplier", "core", "ticks", "source_translation"),
    (
        (2, "0333329666667" * 90, 128, True),
        (5, "7666669233330" * 90, 128, False),
        (2, "1" * 1800, 144, False),
        (5, "1" * 1800, 144, False),
    ),
    ids=("double-strip", "five-relative", "double-uniform", "five-uniform"),
)
def test_installed_cli_consumes_the_checked_relative_endpoint(
    multiplier: int, core: str, ticks: int, source_translation: bool
) -> None:
    python = os.environ.get("NUMBER_COMPILER_INSTALLED_PYTHON")
    if not python:
        pytest.skip("set NUMBER_COMPILER_INSTALLED_PYTHON to the native wheel venv")
    assert os.path.isabs(python)
    fixture = Path(__file__).with_name("installed_native_cli_fixture.py")
    source = "17" + core + "88"
    env = dict(
        installed_environment(),
        NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY="1",
        NUMBER_COMPILER_ENABLE_NATIVE_REVERSE="1",
    )
    result = subprocess.run(
        [
            python,
            "-I",
            str(fixture),
            "relative",
            f"{multiplier}rev10",
            "--seed",
            source,
            "--nth",
            str(ticks),
            "--max-steps",
            str(ticks),
            "--max-state-bits",
            "8192",
            "--max-output-bits",
            "8192",
            "--format",
            "json",
        ],
        check=True,
        capture_output=True,
        text=True,
        env=env,
    )
    reports: dict[str, str] = {}
    for line in result.stderr.splitlines():
        name, _, value = line.partition(" ")
        reports[name] = value
    assert (int(reports["NATIVE_C_CALLS"]) > 0) is not source_translation
    assert (int(reports["TRANSLATED_TILES"]) > 0) is source_translation
    assert json.loads(result.stdout)["value"] == _literal(source, multiplier, ticks)


@pytest.mark.parametrize("multiplier", (2, 5))
@pytest.mark.parametrize("steps", (144, 145))
def test_uniform_clock_with_exact_fringe(multiplier: int, steps: int) -> None:
    native = pytest.importorskip("number_compiler.kernels._reverse_quotients")
    for digit in "0123456789":
        middle = digit * 1800
        for source in (
            "17" + middle + "88",
            "17" + middle[:900] + "4" + middle[901:] + "880",
        ):
            actual, work = native.multiply(source, multiplier, steps, 3)
            assert actual == _literal(source, multiplier, steps)
            assert work[2] == work[3] == 0
            if source.endswith("88"):
                assert work[0] < 7000


@pytest.mark.parametrize(
    ("m", "seed", "cut", "before", "after"),
    (
        (2, 196, 14, 9, 7),
        (2, 73, 14, 0, 8),
        (2, 12345, 13, 1, 3),
        (5, 196, 1, 2, 6),
        (5, 73, 2, 8, 2),
    ),
)
def test_144_four_tick_blocks_do_not_lift_equal_low_annuli(
    m: int, seed: int, cut: int, before: int, after: int
) -> None:
    source = int(_literal(str(seed), m, 160))
    target = int(_literal(str(source), m, 4 * 144))
    assert source % 10**cut == target % 10**cut
    assert source // 10**cut % 10 == before != after == target // 10**cut % 10
    if m == 2 and seed == 73:
        j, rem = divmod(160 * source - int(_literal(str(source), m, 4)), 198)
        k, rem2 = divmod(160 * target - int(_literal(str(target), m, 4)), 198)
        assert rem == rem2 == 0
        assert j % 10**cut == k % 10**cut
        assert (j // 10**cut % 10, k // 10**cut % 10) == (0, 4)


@pytest.mark.parametrize("blocks", (12, 36, 72, 144, 288))
def test_seed196_four_tick_projection_has_a_limited_annulus(blocks: int) -> None:
    source = int(_literal("196", 2, 160))
    target = int(_literal(str(source), 2, 4 * blocks))
    assert source % 10**14 == target % 10**14
    assert source % 10**15 != target % 10**15
    defects: list[int] = []
    for value in (source, target):
        defect, remainder = divmod(160 * value - int(_literal(str(value), 2, 4)), 198)
        assert remainder == 0
        defects.append(defect)
    first, second = defects
    assert first % 10**15 == second % 10**15
    assert first % 10**16 != second % 10**16


def test_installed_supplied_period_checks_each_oriented_word_once() -> None:
    python = os.environ.get("NUMBER_COMPILER_INSTALLED_PYTHON")
    if not python:
        pytest.skip("set NUMBER_COMPILER_INSTALLED_PYTHON to the wheel venv")
    fixture = Path(__file__).with_name("installed_native_cli_fixture.py")
    task = "installed_supplied_period_checks_each_oriented_word_once"
    subprocess.run(
        fixture_command(python, fixture, "relative-task", task),
        check=True,
        timeout=60,
        env=installed_environment(),
    )


@pytest.mark.parametrize(
    ("multiplier", "motif", "fringe_before"),
    [
        (2, "1", 2331),
        (5, "1", 2061),
        (2, "0333329666667", 2259),
        (2, "1533338466666", 2331),
        (5, "5166664833333", 2052),
        (5, "0766669233333", 1997),
    ],
)
def test_extreme_digit_consumes_source_ports_before_fringe(
    multiplier: int, motif: str, fringe_before: int
) -> None:
    native = pytest.importorskip("number_compiler.kernels._reverse_quotients")
    middle = motif * (1800 // len(motif))
    for ticks in (144, 145):
        for borders in (("17", "88"), ("18", "78"), ("", "9"), ("73", "")):
            seed = str(int(borders[0] + middle + borders[1]))
            actual, work = native.multiply(seed, multiplier, ticks, 3)
            assert actual == _literal(seed, multiplier, ticks)
            assert work[2:4] == (0, 0)
            if ticks == 144 and borders == ("17", "88"):
                # Baseline includes the exact two-sided fringe at 636cb438.
                # The new counter includes every reduced fibre and drive gate.
                assert work[1] < fringe_before


def test_installed_five_fibre_work_and_short_fallback() -> None:
    python = os.environ.get("NUMBER_COMPILER_INSTALLED_PYTHON")
    if not python:
        pytest.skip("set NUMBER_COMPILER_INSTALLED_PYTHON to the native wheel venv")
    fixture = Path(__file__).with_name("installed_native_cli_fixture.py")
    task = "installed_five_fibre_work_and_short_fallback"
    subprocess.run(
        fixture_command(python, fixture, "relative-task", task),
        env=dict(installed_environment(), NUMBER_COMPILER_ENABLE_NATIVE_REVERSE="1"),
        check=True,
        timeout=60,
    )
