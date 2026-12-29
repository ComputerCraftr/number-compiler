"""Installed packed-ring acceptance against an independent literal replay."""

import hashlib
import json
import platform
import subprocess
import sys
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import (
    assert_budget_refusal,
    console_command,
    fixture_command,
    installed_interpreter,
)
from tests.support.native_cpp import compile_cpp


@pytest.fixture(scope="module")
def oracle(tmp_path_factory: pytest.TempPathFactory) -> Path:
    binary = tmp_path_factory.mktemp("packed-ring-oracle") / "literal"
    source = Path(__file__).with_name("packed_ring_literal_oracle.cpp")
    compile_cpp(
        source, binary, compiler="c++", flags=("-O2", "-Wall", "-Wextra", "-Werror")
    )
    return binary


@pytest.mark.validation
@pytest.mark.parametrize("multiplier", (2, 5))
@pytest.mark.parametrize(
    "case",
    (
        "short",
        "route",
        pytest.param(
            "nonreturn", marks=(pytest.mark.exhaustive, pytest.mark.explicit_exhaustive)
        ),
        pytest.param(
            "long", marks=(pytest.mark.exhaustive, pytest.mark.explicit_exhaustive)
        ),
    ),
)
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("enabled", ("0", "1"))
@pytest.mark.parametrize(
    ("cache", "surface"), (("fresh", "owner"), ("fresh", "cli"), ("polluted", "owner"))
)
def test_installed_owner_and_cli_against_literal(
    oracle: Path,
    multiplier: int,
    case: str,
    cache: str,
    surface: str,
    mode: Literal["native", "pure"],
    enabled: str,
    tmp_path: Path,
) -> None:
    denominator = 73 if case == "nonreturn" else 137
    repeats = 64 if case in ("short", "route") else 16385
    ticks = {"short": 128, "route": 257}.get(case, 2049)
    expected = subprocess.run(
        [str(oracle), str(multiplier), str(ticks), str(denominator), str(repeats)],
        check=True,
        capture_output=True,
        timeout=240,
    ).stdout
    digest = hashlib.sha256(expected).hexdigest()
    fixture = Path(__file__).with_name("installed_packed_ring_fixture.py")
    python = installed_interpreter(mode)
    command = fixture_command(
        python,
        fixture,
        "--multiplier",
        str(multiplier),
        "--case",
        case,
        "--cache",
        cache,
        "--surface",
        surface,
        "--enabled",
        enabled,
        "--expected-sha256",
        digest,
        "--trace",
    )
    result = subprocess.run(
        command,
        cwd=tmp_path,
        env=installed_environment(),
        check=True,
        capture_output=True,
        text=True,
        timeout=240,
    )
    packet = json.loads(result.stdout)
    assert packet["sha256"] == digest
    if surface == "owner":
        assert packet["native_calls"] >= packet["counters"].get(
            "reflected_h_cyclic_native_batches", 0
        )
    if mode == "pure" or enabled == "0" or case == "short":
        assert packet["native_calls"] == 0
    if mode == "native" and enabled == "1" and case in ("route", "long"):
        assert packet["native_calls"] > 0
        if surface == "owner":
            assert packet["counters"].get("reflected_h_cyclic_native_batches", 0) > 0
    print(json.dumps({"wheel": mode, **packet}, sort_keys=True))
    if mode == "native":
        timing = subprocess.run(
            command[:-1],
            cwd=tmp_path,
            env=installed_environment(),
            check=True,
            capture_output=True,
            text=True,
            timeout=240,
        )
        timing_packet = json.loads(timing.stdout)
        assert timing_packet["sha256"] == digest
        assert timing_packet["timing_instrumented"] is False
        print(json.dumps({"wheel": mode, **timing_packet}, sort_keys=True))

    # This additionally invokes the actual console-script executable.  The long
    # seed exceeds Linux's per-argument limit, so it is tested via the same
    # installed entry point above without claiming an OS argv launch.
    if case in ("short", "route") and surface == "cli" and enabled == "0":
        seed = str(
            ((10**8 - 1) // denominator) * ((10 ** (8 * repeats) - 1) // (10**8 - 1))
        )
        console_result = subprocess.run(
            console_command(
                python,
                f"{multiplier}rev10",
                "--seed",
                seed,
                "--nth",
                str(ticks),
                "--max-state-bits",
                "500000",
            ),
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            check=True,
            timeout=60,
        )
        assert hashlib.sha256(console_result.stdout.strip()).hexdigest() == digest


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("setting", ("default", "off-default"))
def test_default_wide_owner_matches_literal_and_route(
    oracle: Path, mode: Literal["native", "pure"], setting: str, tmp_path: Path
) -> None:
    here = Path(__file__).parent
    literal = subprocess.run(
        [str(oracle), "5", "2049", "137", "16385"],
        check=True,
        capture_output=True,
        timeout=30,
    ).stdout
    expected = hashlib.sha256(literal).hexdigest()
    python = installed_interpreter(mode)
    result = subprocess.run(
        fixture_command(
            python,
            here / "installed_packed_ring_fixture.py",
            "--multiplier",
            "5",
            "--case",
            "long",
            "--cache",
            "fresh",
            "--surface",
            "owner",
            "--enabled",
            setting,
            "--expected-sha256",
            expected,
            "--trace",
        ),
        cwd=tmp_path,
        env=installed_environment(),
        check=True,
        capture_output=True,
        text=True,
        timeout=60,
    )
    packet = json.loads(result.stdout)
    assert packet["sha256"] == expected
    auto_expected = (
        mode == "native"
        and setting == "default"
        and sys.platform == "darwin"
        and platform.machine().lower() in {"arm64", "aarch64"}
    )
    batches = packet["counters"].get("reflected_h_cyclic_native_batches", 0)
    if auto_expected:
        assert packet["native_calls"] == batches == 1
        counters = packet["counters"]
        assert counters["reflected_h_periodic_plan_preparations"] == 1
        assert counters["reflected_h_periodic_plan_reuses"] == 1
        skipped = counters["reflected_h_cyclic_native_skipped"]
        assert skipped >= 800
        assert counters["reflected_h_cyclic_native_steps"] + skipped == 1024
        assert counters["reflected_h_cyclic_local_cells"] <= 2_700_000
        assert counters["reflected_h_computed_cones"] == 0
        assert counters["reflected_h_primitive_transitions"] == 0
    else:
        assert packet["native_calls"] == 0
        assert batches == 0


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize(
    ("multiplier", "case", "first", "last"),
    (
        (2, "fringe-left", (14, 14), (85, 7)),
        (2, "fringe-right", (84, 14), (85, 17)),
        (5, "fringe-left", (14, 15), (84, 7)),
        (5, "fringe-right", (84, 15), (84, 17)),
    ),
)
def test_installed_ordered_physical_fringes_against_direct_oracle(
    mode: Literal["native", "pure"],
    case: str,
    first: tuple[int, int],
    last: tuple[int, int],
    tmp_path: Path,
    multiplier: int,
) -> None:
    prefix, suffix = ("41", "70") if case == "fringe-left" else ("48", "71")
    motif = "4158" if multiplier == 2 else "5148"
    literal = int(prefix + motif * 200 + suffix)
    for _ in range(257):
        literal = multiplier * int(str(literal)[::-1])
    digest = hashlib.sha256(str(literal).encode("ascii")).hexdigest()
    fixture = Path(__file__).with_name("installed_packed_ring_fixture.py")
    python = installed_interpreter(mode)
    command = fixture_command(
        python,
        fixture,
        "--multiplier",
        str(multiplier),
        "--case",
        case,
        "--cache",
        "fresh",
        "--surface",
        "owner",
        "--enabled",
        "1",
        "--expected-sha256",
        digest,
        "--trace",
    )
    result = subprocess.run(
        command,
        cwd=tmp_path,
        env=installed_environment(),
        check=True,
        capture_output=True,
        text=True,
        timeout=60,
    )
    packet = json.loads(result.stdout)
    assert packet["sha256"] == digest
    counts = packet["counters"]
    ffi = packet["native_ffi"]
    if mode == "native":
        assert packet["source_edges"] == {
            "first": list(first),
            "last": list(last),
            "horizon": 128,
        }
        assert counts["reflected_h_periodic_plan_preparations"] == 1
        assert counts["reflected_h_periodic_plan_reuses"] == 1
        assert packet["native_calls"] >= 1 and ffi["batch"] >= 1 and ffi["edges"] >= 1
        assert counts["reflected_h_cyclic_native_batches"] >= 1
        assert 0 < counts["reflected_h_cyclic_local_cells"] <= 50_000
    else:
        assert packet["native_calls"] == 0 and ffi == {"batch": 0, "edges": 0}


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("multiplier", (2, 5))
@pytest.mark.parametrize("case", ("fringe-left", "fringe-right"))
@pytest.mark.parametrize("limit", ("state", "steps"))
def test_installed_fringe_preserves_budget_refusal(
    mode: Literal["native", "pure"],
    multiplier: int,
    case: str,
    limit: str,
    tmp_path: Path,
) -> None:
    prefix, suffix = ("41", "70") if case == "fringe-left" else ("48", "71")
    motif = "4158" if multiplier == 2 else "5148"
    seed = prefix + motif * 200 + suffix
    options = (
        ["--max-state-bits", "16", "--max-steps", "257"]
        if limit == "state"
        else ["--max-state-bits", "4096", "--max-steps", "256"]
    )
    outputs: list[tuple[int, str, str]] = []
    for enabled in ("0", "1"):
        env = installed_environment()
        env.update(
            NUMBER_COMPILER_ENABLE_NATIVE_REVERSE="1",
            NUMBER_COMPILER_ENABLE_PERIODIC_NATIVE=enabled,
            NUMBER_COMPILER_ENABLE_PERIODIC_NATIVE_X5=enabled,
        )
        result = subprocess.run(
            console_command(
                installed_interpreter(mode),
                f"{multiplier}rev10",
                "--seed",
                seed,
                "--nth",
                "257",
                "--format",
                "json",
                *options,
            ),
            cwd=tmp_path,
            env=env,
            capture_output=True,
            text=True,
            timeout=60,
        )
        assert_budget_refusal(result, options[0] if limit == "state" else "--max-steps")
        outputs.append((result.returncode, result.stdout, result.stderr))
    assert outputs[0] == outputs[1]
