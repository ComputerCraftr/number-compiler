"""Installed CLI evidence for the source-bound November 28 Q19 paths."""

import json
import platform
import subprocess
from pathlib import Path
from typing import cast

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import find_installed_interpreter
from tests.support.reference_arithmetic import literal_reverse_add
from tests.support.report_values import pop_observation_counters


@pytest.fixture
def installed_cli() -> Path:
    python = find_installed_interpreter("native")
    if python is None:
        pytest.skip("requires a fresh native installed wheel")
    return Path(python).with_name("number-compiler")


def _run(
    cli: Path, args: list[str], *, native: bool | None
) -> tuple[dict[str, object], dict[str, int | None]]:
    env = installed_environment()
    if native is None:
        env.pop("NUMBER_COMPILER_ENABLE_NATIVE_REVERSE", None)
    else:
        env["NUMBER_COMPILER_ENABLE_NATIVE_REVERSE"] = "1" if native else "0"
    completed = subprocess.run(
        [str(cli), "reverse-add", *args, "--info", "metrics", "--format", "json"],
        env=env,
        capture_output=True,
        text=True,
        timeout=15,
        check=True,
    )
    packet: dict[str, object] = json.loads(completed.stdout)
    counters = pop_observation_counters(packet)
    work = dict(
        cast(list[tuple[str, int]] | None, counters["reverse_quotient_work"]) or ()
    )
    return packet, {
        **work,
        "source_ticks": cast(int | None, counters["reverse_laurent_source_ticks"]),
        "native_digit_visits": cast(
            int | None, counters["reverse_laurent_native_digit_visits"]
        ),
    }


@pytest.mark.validation
@pytest.mark.parametrize(("generation", "modulus"), ((511, 7), (512, 7), (1025, 198)))
def test_weighted_laurent_installed_dispatch(
    installed_cli: Path, generation: int, modulus: int
) -> None:
    args = [
        "--seed",
        "196",
        "--nth",
        str(generation),
        "--no-value",
        "--info",
        "temporal.matrix",
        "--temporal-matrix-kind",
        "innovation",
        "--temporal-matrix-modulus",
        str(modulus),
    ]
    native, native_work = _run(installed_cli, args, native=True)
    exact, fallback_work = _run(installed_cli, args, native=False)
    automatic, auto_work = _run(installed_cli, args, native=None)
    assert native == exact
    assert automatic == exact
    assert not fallback_work.get("laurent_weighted_bands")
    assert native_work["source_ticks"] == generation
    auto_admitted = platform.system() == "Darwin" and platform.machine().lower() in {
        "arm64",
        "aarch64",
    }
    if generation >= 512:
        if auto_admitted and generation == 512:
            assert auto_work["laurent_weighted_bands"] == (generation + 1) // 2
            assert (auto_work["laurent_weighted_tiles"] or 0) > 0
        else:
            assert not auto_work.get("laurent_weighted_bands")
        assert native_work["laurent_weighted_bands"] == (generation + 1) // 2
        assert (native_work["laurent_weighted_tiles"] or 0) > 0
        assert not native_work["native_digit_visits"]
    else:
        assert not auto_work.get("laurent_weighted_bands")
        assert not native_work.get("laurent_weighted_bands")
        assert (native_work["native_digit_visits"] or 0) > 0


@pytest.mark.validation
def test_weighted_laurent_missing_extension_uses_exact_installed_fallback() -> None:
    python = find_installed_interpreter("pure")
    if python is None:
        pytest.skip("requires a fresh pure-Python installed wheel")
    cli = Path(python).with_name("number-compiler")
    args = [
        "--seed",
        "196",
        "--nth",
        "512",
        "--no-value",
        "--info",
        "temporal.matrix",
        "--temporal-matrix-kind",
        "innovation",
        "--temporal-matrix-modulus",
        "198",
    ]
    automatic, auto_work = _run(cli, args, native=None)
    exact, exact_work = _run(cli, args, native=False)
    assert automatic == exact
    assert not auto_work.get("laurent_weighted_bands")
    assert auto_work == exact_work


@pytest.mark.validation
@pytest.mark.parametrize(("seed", "squares"), ((4999405500, 1), (4999405510, 0)))
def test_inverse_separator_installed_source_guard(
    installed_cli: Path, seed: int, squares: int
) -> None:
    args = ["--seed", str(seed), "--nth", "64"]
    result, work = _run(installed_cli, args, native=False)
    assert work.get("inverse_separator_squares", 0) == squares
    assert result["value"] == str(literal_reverse_add(seed, 64))


@pytest.mark.validation
@pytest.mark.parametrize(
    ("copies", "broken", "squares"),
    ((2048, False, 1), (2048, True, 0), (384, False, 0)),
)
def test_inverse_birth_installed_source_guard(
    installed_cli: Path, copies: int, broken: bool, squares: int
) -> None:
    seed = "90" * copies + "9"
    if broken:
        seed = seed[:8] + "09" + seed[10:]
    args = ["--seed", seed, "--nth", "64"]
    result, work = _run(installed_cli, args, native=False)
    assert work.get("inverse_separator_squares", 0) == squares
    assert result["value"] == str(literal_reverse_add(int(seed), 64))


def _weighted_checkpoint_tiles(installed_cli: Path, seed: str) -> int:
    args = [
        "--seed",
        seed,
        "--nth",
        "512",
        "--no-value",
        "--info",
        "temporal.matrix",
        "--temporal-matrix-kind",
        "innovation",
        "--temporal-matrix-modulus",
        "198",
    ]
    candidate, work = _run(installed_cli, args, native=True)
    automatic, automatic_work = _run(installed_cli, args, native=None)
    exact, _ = _run(installed_cli, args, native=False)
    assert candidate == automatic == exact
    if platform.system() == "Darwin" and platform.machine().lower() in {
        "arm64",
        "aarch64",
    }:
        assert automatic_work["laurent_weighted_bands"] == 256
        assert (
            automatic_work["laurent_weighted_tiles"] == work["laurent_weighted_tiles"]
        )
    assert work["laurent_weighted_bands"] == 256
    tiles = work["laurent_weighted_tiles"]
    assert tiles is not None and tiles > 0
    return tiles


@pytest.mark.validation
@pytest.mark.parametrize(
    ("seed", "tile_limit"), (("4999405500", 3906), ("4999405510", 3880))
)
def test_weighted_inverse_eq_preserves_the_ordered_midpoint(
    installed_cli: Path, seed: str, tile_limit: int
) -> None:
    assert _weighted_checkpoint_tiles(installed_cli, seed) <= tile_limit


@pytest.mark.validation
@pytest.mark.parametrize("second", (15, 14))
def test_weighted_resetting_bulk_uses_live_cli_source(
    installed_cli: Path, second: int
) -> None:
    half = (3, 7) + (4, second) * 1071 + (8, 12)
    digits = tuple(min(pair, 9) for pair in half)
    other = tuple(pair - digit for pair, digit in zip(half, digits, strict=True))
    seed = "".join(map(str, (*digits, *reversed(other))))
    assert (_weighted_checkpoint_tiles(installed_cli, seed) < 100_000) == (second == 15)
