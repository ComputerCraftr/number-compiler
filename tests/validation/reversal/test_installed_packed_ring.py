"""Installed packed-ring acceptance against an independent literal replay."""

import hashlib
import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import (
    console_command,
    fixture_command,
    installed_interpreter,
)


@pytest.fixture(scope="module")
def oracle(tmp_path_factory: pytest.TempPathFactory) -> Path:
    binary = tmp_path_factory.mktemp("packed-ring-oracle") / "literal"
    source = Path(__file__).with_name("packed_ring_literal_oracle.cpp")
    subprocess.run(
        [
            "c++",
            "-std=c++20",
            "-O2",
            "-Wall",
            "-Wextra",
            "-Werror",
            str(source),
            "-o",
            str(binary),
        ],
        check=True,
        timeout=60,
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
