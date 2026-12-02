"""Check the bounded five-reverse kernel through its installed CLI."""

from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.host_platform import HostPlatform, host_platform
from tests.support.installed_wheel_fixture import (
    console_command,
    find_installed_interpreter,
    fixture_command,
)

pytestmark = pytest.mark.validation


def _literal(seed: int, steps: int) -> int:
    for _ in range(steps):
        seed = 5 * int(str(seed)[::-1])
    return seed


def test_installed_five_reverse_native_and_refused_paths() -> None:
    installed = find_installed_interpreter("native")
    if installed is None:
        pytest.importorskip("number_compiler.kernels._reverse_quotients")
    else:
        assert Path(installed).is_absolute() and Path(installed).is_file()
    fixture = Path(__file__).with_name("installed_native_cli_fixture.py")
    results: dict[str, subprocess.CompletedProcess[str]] = {}
    for label, enabled, seed, ticks, bits in (
        ("native", True, 73, 1024, 8192),
        ("fallback", False, 73, 1024, 8192),
        ("short", True, 73, 16, 8192),
        ("prethreshold", True, 73, 63, 8192),
        ("native_short", True, 73, 64, 8192),
        ("native_short_fallback", False, 73, 64, 8192),
        ("native_middle", True, 73, 96, 8192),
        ("native_before_old_threshold", True, 73, 127, 8192),
        ("native_short_wide", True, int("123456789" * 17), 64, 8192),
        ("unmeasured_width", True, 1 << 512, 64, 8192),
        ("bounded_short_fallback", True, 73, 64, 128),
        ("zero_short", True, 0, 64, 8192),
        ("native_threshold", True, 73, 128, 8192),
        ("native_wide", True, int("123456789" * 17), 128, 8192),
        ("bounded_fallback", True, 73, 512, 512),
        ("native_odd", True, 30, 513, 8192),
        ("refused_short", True, 6, 128, 4),
        ("refused_short_fallback", False, 6, 128, 4),
        ("refused", True, 6, 512, 4),
        ("refused_fallback", False, 6, 512, 4),
    ):
        env = installed_environment() if installed else dict(os.environ)
        env.pop("NUMBER_COMPILER_ENABLE_NATIVE_REVERSE", None)
        if enabled:
            env["NUMBER_COMPILER_ENABLE_NATIVE_REVERSE"] = "1"
        else:
            env["NUMBER_COMPILER_ENABLE_NATIVE_REVERSE"] = "0"
        command = [
            installed or sys.executable,
            *(["-I"] if installed else []),
            str(fixture),
            "five" if installed else "five-source",
            "5rev10",
            "--seed",
            str(seed),
            "--nth",
            str(ticks),
            "--max-steps",
            str(ticks),
            "--max-state-bits",
            str(bits),
            "--max-output-bits",
            "8192",
            "--format",
            "json",
        ]
        result = subprocess.run(command, capture_output=True, text=True, env=env)
        calls = int(result.stderr.strip().split("NATIVE_C_CALLS ")[-1])
        assert (calls > 0) == (
            label.startswith("native") and label != "native_short_fallback"
        )
        if label.startswith("refused"):
            assert result.returncode != 0
        else:
            assert result.returncode == 0
            assert json.loads(result.stdout)["value"] == str(_literal(seed, ticks))
        if label == "native":
            work = json.loads(result.stderr.split("NATIVE_WORK ")[1].splitlines()[0])
            assert work[:6] == [13803, 486, 0, 0, 500, 2000]
        results[label] = result
    assert results["native"].stdout == results["fallback"].stdout
    assert results["native_short"].stdout == results["native_short_fallback"].stdout
    assert results["refused"].returncode == results["refused_fallback"].returncode
    assert (
        results["refused_short"].returncode
        == results["refused_short_fallback"].returncode
    )


def _automatic_environment() -> dict[str, str]:
    env = installed_environment()
    for flag in (
        "NUMBER_COMPILER_ENABLE_NATIVE_REVERSE",
        "NUMBER_COMPILER_ENABLE_5REV10_NATIVE",
        "NUMBER_COMPILER_ENABLE_REV10_DENSE",
        "NUMBER_COMPILER_ENABLE_REV10_FRONT",
    ):
        env.pop(flag, None)
    return env


def test_linux_auto_small_source_and_portable_fallback() -> None:
    installed = find_installed_interpreter("native")
    pure = find_installed_interpreter("pure")
    host = host_platform()
    if (
        not installed
        or not pure
        or host not in {HostPlatform("linux", "x86_64"), HostPlatform("linux", "arm64")}
    ):
        pytest.skip("requires installed Linux x86-64 or ARM64 native and pure wheels")
    minimum, maximum = (1024, 4096) if host.machine == "arm64" else (512, 1024)
    fixture = Path(__file__).with_name("installed_native_cli_fixture.py")
    env = _automatic_environment()
    state_bits = 32768 if host.machine == "arm64" else 8192
    cases = [
        (73, minimum - 1, state_bits, False),
        (120, minimum, state_bits, True),
        (196, maximum, state_bits, True),
        ((1 << 511) + 713, maximum, state_bits, True),
        (1 << 512, minimum, state_bits, False),
        (73, maximum + 1, state_bits, False),
    ]
    if host.machine == "arm64":
        # The native bound admits worst-case growth, even when this exact
        # trajectory stays within a smaller state budget on the portable path.
        cases.append((196, maximum, 8192, False))
    for seed, ticks, state_bits, admitted in cases:
        args = [
            "5rev10",
            "--seed",
            str(seed),
            "--nth",
            str(ticks),
            "--max-steps",
            str(ticks),
            "--max-state-bits",
            str(state_bits),
            "--max-output-bits",
            "8192",
            "--format",
            "json",
        ]
        native = subprocess.run(
            fixture_command(installed, fixture, "five", *args),
            capture_output=True,
            text=True,
            timeout=60,
            check=True,
            env=env,
        )
        portable = subprocess.run(
            console_command(pure, *args),
            capture_output=True,
            text=True,
            timeout=60,
            check=True,
            env=env,
        )
        assert native.stdout == portable.stdout
        assert json.loads(native.stdout)["value"] == str(_literal(seed, ticks))
        calls = int(native.stderr.strip().split("NATIVE_C_CALLS ")[-1])
        assert calls == int(admitted)


@pytest.fixture
def installed_arm64() -> str:
    installed = find_installed_interpreter("native")
    host = host_platform()
    if installed is None or host.system != "macos":
        pytest.skip("requires the installed macOS ARM64 native wheel")
    if host.machine != "arm64":
        pytest.skip("automatic dispatch is measured on ARM64")
    return installed


@pytest.mark.parametrize(
    ("seed", "ticks"), ((73, 1024), (196, 1024), (73, 4096), (1 << 511, 1024))
)
def test_automatic_small_source_matches_portable_endpoint(
    installed_arm64: str, seed: int, ticks: int
) -> None:
    fixture = Path(__file__).with_name("installed_native_cli_fixture.py")
    packets: list[dict[str, object]] = []
    for disabled in (False, True):
        env = installed_environment()
        for flag in (
            "NUMBER_COMPILER_ENABLE_NATIVE_REVERSE",
            "NUMBER_COMPILER_ENABLE_5REV10_NATIVE",
            "NUMBER_COMPILER_ENABLE_REV10_DENSE",
            "NUMBER_COMPILER_ENABLE_REV10_FRONT",
        ):
            env.pop(flag, None)
        if disabled:
            env["NUMBER_COMPILER_ENABLE_5REV10_NATIVE"] = "0"
        result = subprocess.run(
            [
                installed_arm64,
                "-I",
                str(fixture),
                "five",
                "5rev10",
                "--seed",
                str(seed),
                "--nth",
                str(ticks),
                "--max-steps",
                str(ticks),
                "--max-state-bits",
                "32768",
                "--max-output-bits",
                "32768",
                "--format",
                "json",
            ],
            capture_output=True,
            text=True,
            timeout=60,
            check=True,
            env=env,
        )
        calls = int(result.stderr.strip().split("NATIVE_C_CALLS ")[-1])
        assert calls == (0 if disabled else 1)
        if not disabled:
            work = json.loads(result.stderr.split("NATIVE_WORK ")[1].splitlines()[0])
            assert work[0] > 0 and work[2] == work[3] == 0
        packet: dict[str, object] = json.loads(result.stdout)
        assert packet["value"] == str(_literal(seed, ticks))
        packets.append(packet)
    assert packets[0] == packets[1]


def test_automatic_dispatch_keeps_unadmitted_and_missing_native_paths(
    installed_arm64: str,
) -> None:
    pure = find_installed_interpreter("pure")
    if pure is None:
        pytest.skip("requires both installed wheels")
    fixture = Path(__file__).with_name("installed_native_cli_fixture.py")
    env = _automatic_environment()
    for seed, ticks, bits in (
        (73, 1023, 8192),
        (0, 1024, 8192),
        (6, 1024, 4),
        (1 << 512, 1024, 8192),
    ):
        args = [
            "5rev10",
            "--seed",
            str(seed),
            "--nth",
            str(ticks),
            "--max-steps",
            str(ticks),
            "--max-state-bits",
            str(bits),
            "--max-output-bits",
            "8192",
            "--format",
            "json",
        ]
        actual = subprocess.run(
            [installed_arm64, "-I", str(fixture), "five", *args],
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
            env=env,
        )
        reference = subprocess.run(
            console_command(pure, *args),
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
            env=env,
        )
        assert actual.returncode == reference.returncode
        assert actual.stdout == reference.stdout
        assert int(actual.stderr.strip().split("NATIVE_C_CALLS ")[-1]) == 0

    args = [
        "5rev10",
        "--seed",
        "73",
        "--nth",
        "1024",
        "--max-steps",
        "1024",
        "--max-state-bits",
        "8192",
        "--format",
        "json",
    ]
    missing = subprocess.run(
        console_command(pure, *args),
        capture_output=True,
        text=True,
        timeout=60,
        check=True,
        env=env,
    )
    assert json.loads(missing.stdout)["value"] == str(_literal(73, 1024))
