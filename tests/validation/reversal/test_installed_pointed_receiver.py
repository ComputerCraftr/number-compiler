"""Observe the installed pointed CLI action and its exact fringe route."""

import json
import os
import subprocess
from collections.abc import Callable, Collection
from decimal import Context, Decimal, Inexact, Rounded
from pathlib import Path

import pytest

from devtools.checks.installed_environment import installed_environment
from number_compiler.api.json_output import is_string_object_mapping
from number_compiler.sequences.double_reverse.stencil_moore import stencil_cell
from tests.sequences.reverse_add.support.reverse_add_source_data import (
    iterate_double_reverse,
)
from tests.support.installed_wheel_fixture import assert_budget_refusal, fixture_command


def _installed() -> tuple[str, Path]:
    installed = os.environ.get("NUMBER_COMPILER_INSTALLED_PYTHON")
    if installed is None:
        pytest.skip("requires an installed number-compiler wheel")
    return installed, Path(__file__).with_name("installed_native_cli_fixture.py")


def _work(result: subprocess.CompletedProcess[str]) -> dict[str, object]:
    _, marker, profile = result.stderr.rpartition("POINTED_WORK ")
    assert marker, result.stderr
    work: object = json.loads(profile)
    assert is_string_object_mapping(work)
    return dict(work)


@pytest.mark.validation
@pytest.mark.parametrize(
    ("ticks", "position", "bits", "receives", "reads", "cones"),
    [(4, 4, 4096, 1, 5, 0), (4, 0, 4096, 0, 0, 1), (4, 4, 19, 0, 0, 0)],
)
def test_installed_receiving_route(
    ticks: int, position: int, bits: int, receives: int, reads: int, cones: int
) -> None:
    installed, fixture = _installed()
    seed = 173488
    command = [
        installed,
        "-B",
        "-I",
        str(fixture),
        "pointed",
        "2rev10",
        "--seed",
        str(seed),
        "--nth",
        str(ticks),
        "--max-state-bits",
        str(bits),
        "--no-value",
        "--info",
        "spatial.stencil",
        "--spatial-stencil-position",
        str(position),
        "--format",
        "json",
    ]
    result = subprocess.run(
        command, capture_output=True, text=True, timeout=30, env=installed_environment()
    )
    assert _work(result) == {
        "receiving_actions": receives,
        "selected_source_reads": reads,
        "cone_calls": cones,
    }
    if bits == 19:
        assert_budget_refusal(result)
        return
    assert result.returncode == 0, result.stderr
    value = iterate_double_reverse(seed, ticks)
    packet = json.loads(result.stdout)
    stencil = packet["info"]["spatial.stencil"]
    assert packet["value"] is None and stencil["position"] == position
    assert stencil["digit"] == int(str(value)[-position - 1])
    assert stencil["width"] == len(str(value))
    assert stencil["paired_steps"] == 2 and stencil["prefix_steps"] == 0


@pytest.mark.validation
def test_installed_four_cell_source_guard_skips_the_fifth_read() -> None:
    installed, fixture = _installed()
    seed = 17580588
    result = subprocess.run(
        [
            installed,
            "-B",
            "-I",
            str(fixture),
            "pointed",
            "2rev10",
            "--seed",
            str(seed),
            "--nth",
            "4",
            "--no-value",
            "--info",
            "spatial.stencil",
            "--spatial-stencil-position",
            "4",
            "--format",
            "json",
        ],
        capture_output=True,
        text=True,
        timeout=30,
        env=installed_environment(),
    )
    assert result.returncode == 0, result.stderr
    assert _work(result) == {
        "receiving_actions": 1,
        "selected_source_reads": 4,
        "cone_calls": 0,
    }
    point = json.loads(result.stdout)["info"]["spatial.stencil"]
    assert point["digit"] == int(str(iterate_double_reverse(seed, 4))[-5])


def _literal_seed_one_rows(targets: Collection[int]) -> dict[int, str]:
    """Independent decimal arithmetic retaining only the requested fixtures."""
    last = max(targets)
    row = "1"
    advance = _literal_decimal_step(last + 1)
    rows: dict[int, str] = {}
    for tick in range(last + 1):
        if tick in targets:
            rows[tick] = row
        if tick < last:
            row = advance(row)
    return rows


def _literal_decimal_step(width: int) -> Callable[[str], str]:
    context = Context(prec=width, traps=[Inexact, Rounded])
    two = Decimal(2)

    def step(row: str) -> str:
        return str(context.multiply(Decimal(row[::-1]), two))

    return step


@pytest.fixture(scope="module")
def cut415_rows() -> dict[int, str]:
    requested = {9963, 9967, 9969}
    for anchor, phase in ((16384, 143), (24576, 39)):
        for sheet in (1, 2):
            tick = anchor + 4 * (216 * sheet + phase)
            requested.update((tick, tick + 2, tick + 4))
    return _literal_seed_one_rows(requested)


def _read_aperture(
    tmp_path: Path, name: str, source_row: str, digit: int
) -> dict[str, object]:
    installed, fixture = _installed()
    source = tmp_path / name
    source.write_text(source_row, encoding="ascii")
    result = subprocess.run(
        fixture_command(installed, fixture, "pointed-api", str(source), "414"),
        capture_output=True,
        text=True,
        timeout=25,
        env=installed_environment(),
    )
    assert result.returncode == 0, result.stderr
    assert json.loads(result.stdout) == {"digit": digit}
    return _work(result)


def _source_read_count(source: str, position: int) -> int:
    """Predict whether both physical inlet classes give the same point."""
    values = tuple(int(source[-1 - (position - 3 + offset)]) for offset in range(4))
    a, b, c, d = values

    def response(e: int) -> int:
        return stencil_cell(
            stencil_cell(e, d, c), stencil_cell(d, c, b), stencil_cell(c, b, a)
        )

    return 4 if response(0) == response(5) else 5


@pytest.mark.validation
@pytest.mark.parametrize(
    ("anchor", "phase", "expected"),
    [(16384, 143, ((1, 7), (0, 5))), (24576, 39, ((0, 5), (1, 7)))],
)
def test_cut415_carry_distinction_precedes_the_digit(
    tmp_path: Path,
    cut415_rows: dict[int, str],
    anchor: int,
    phase: int,
    expected: tuple[tuple[int, int], tuple[int, int]],
) -> None:
    ticks = tuple(anchor + 4 * (216 * sheet + phase) for sheet in (1, 2))
    earlier, later = (cut415_rows[tick] for tick in ticks)
    assert earlier[-415:] == later[-415:]
    assert earlier[-415] == later[-415] == "7"
    assert earlier[-416] != later[-416]
    for tick, (carry, digit) in zip(ticks, expected, strict=True):
        midpoint = cut415_rows[tick + 2]
        lower, inward = int(midpoint[-416]), int(midpoint[-417])
        assert (2 * (lower % 5) + inward // 5) // 5 == carry
        assert int(cut415_rows[tick + 4][-415]) == digit
        assert _read_aperture(
            tmp_path, f"seed-one-{tick}.txt", cut415_rows[tick], digit
        ) == {
            "receiving_actions": 1,
            "selected_source_reads": _source_read_count(cut415_rows[tick], 414),
            "cone_calls": 0,
        }


@pytest.mark.validation
def test_seed_one_cut415_requires_a_source_owned_aperture(
    tmp_path: Path, cut415_rows: dict[int, str]
) -> None:
    installed, fixture = _installed()
    assert cut415_rows[9967][-415] == "6"
    assert cut415_rows[9969][-415] == "4"
    assert _read_aperture(tmp_path, "seed-one-9963.txt", cut415_rows[9963], 6) == {
        "receiving_actions": 1,
        "selected_source_reads": 4,
        "cone_calls": 0,
    }
    result = subprocess.run(
        [
            installed,
            "-B",
            "-I",
            str(fixture),
            "pointed",
            "2rev10",
            "--seed",
            "1",
            "--nth",
            "9967",
            "--no-value",
            "--info",
            "spatial.stencil",
            "--spatial-stencil-position",
            "414",
            "--format",
            "json",
        ],
        capture_output=True,
        text=True,
        timeout=25,
        env=installed_environment(),
    )
    assert result.returncode == 0, result.stderr
    stencil = json.loads(result.stdout)["info"]["spatial.stencil"]
    assert stencil["digit"] == 6 and stencil["width"] == len(cut415_rows[9967])
    assert stencil["scope"] == "source-certified suffix point"
    assert _work(result) == {
        "receiving_actions": 0,
        "selected_source_reads": 0,
        "cone_calls": 0,
    }


@pytest.mark.validation
def test_cut415_altered_border_uses_exact_fallback(
    tmp_path: Path,
    cut415_rows: dict[int, str],
) -> None:
    source = cut415_rows[9963][:-1] + "0"
    step = _literal_decimal_step(len(source) + 5)
    digit = int(step(step(step(step(source))))[-415])
    work = _read_aperture(tmp_path, "altered-border.txt", source, digit)
    assert work["receiving_actions"] == 0
    assert work["selected_source_reads"] == 0
