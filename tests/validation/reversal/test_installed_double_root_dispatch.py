"""Installed automatic 2rev10 root dispatch and exact opt-out controls."""

from __future__ import annotations

import hashlib
import json
import subprocess
from pathlib import Path
from typing import Any, Literal, cast

import pytest

from devtools.checks.host_platform import host_platform
from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import (
    console_command,
    find_installed_interpreter,
    fixture_command,
)

pytestmark = pytest.mark.validation


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_bounded_source_action_reuses_issued_receipt(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = find_installed_interpreter(mode)
    if python is None:
        pytest.skip("set the appropriate installed wheel interpreter")
    fixture = Path(__file__).with_name("rev10_bounded_action_fixture.py")
    result = subprocess.run(
        fixture_command(python, fixture, mode),
        env=installed_environment(),
        cwd=tmp_path,
        capture_output=True,
        text=True,
        timeout=10,
        check=True,
    )
    packet = json.loads(result.stdout)
    assert packet["retained"][0] > 0 and packet["retained"][1] > 0


def _run(
    seed: int, ticks: int, bits: int, enabled: bool, *, pure: bool = False
) -> tuple[int, dict[str, Any] | str]:
    python = find_installed_interpreter("pure" if pure else "native")
    if python is None:
        pytest.skip("set the appropriate installed wheel interpreter")
    env = installed_environment()
    if enabled:
        env.pop("NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY", None)
    else:
        env["NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY"] = "0"
    process = subprocess.run(
        console_command(
            python,
            "2rev10",
            "--seed",
            str(seed),
            "--nth",
            str(ticks),
            "--max-steps",
            str(ticks),
            "--max-state-bits",
            str(bits),
            "--max-output-bits",
            str(bits),
            "--info",
            "metrics",
            "--format",
            "json",
        ),
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
        env=env,
    )
    packet = (
        cast(dict[str, Any], json.loads(process.stdout))
        if process.stdout
        else process.stderr
    )
    return process.returncode, packet


@pytest.mark.parametrize(
    ("seed", "ticks", "bits", "digest"),
    (
        (
            73,
            4096,
            8192,
            "27469963fad20945c64c7a89b4fdf1a485039e5e8cfe441b15cc4ddaf835e8ce",
        ),
        (
            196,
            4096,
            8192,
            "99fc540f0be06f693927c2c49dce12dfff6d5cf948905bd258afd59bbdc6d86c",
        ),
        (
            73,
            16384,
            65536,
            "3e7547fe009396cbf83264684ccacca62f093bdab58d13d30c1f5543bc904420",
        ),
        (
            196,
            16384,
            65536,
            "8fb65ee421b7e10a18decf186fae2fef9f00d1e3b8c96130c4df27b99052f85b",
        ),
    ),
)
def test_installed_root_dispatch_and_optout(
    seed: int, ticks: int, bits: int, digest: str
) -> None:
    auto_code, automatic = _run(seed, ticks, bits, True)
    old_code, fallback = _run(seed, ticks, bits, False)
    assert auto_code == old_code == 0
    assert isinstance(automatic, dict) and isinstance(fallback, dict)
    assert automatic["value"] == fallback["value"]
    assert hashlib.sha256(automatic["value"].encode()).hexdigest() == digest
    work = automatic["info"]["metrics"]["execution_metrics"]["construction"]
    rows = dict(work["packed_diagonal_work"])["row_evaluations"]
    if host_platform().extended_root:
        assert work["composite_applications"] == 1 and rows == 0
    else:
        assert rows > 0
    fallback_work = fallback["info"]["metrics"]["execution_metrics"]["construction"]
    assert dict(fallback_work["packed_diagonal_work"])["row_evaluations"] > 0


def test_installed_root_keeps_state_bit_refusal() -> None:
    code, packet = _run(196, 4096, 4096, True)
    assert code == 2
    assert isinstance(packet, dict)
    assert packet["status"] == "budget_exhausted"
    assert "state-bit budget" in packet["error"]["message"]


def test_installed_pure_wheel_keeps_exact_fallback() -> None:
    code, packet = _run(196, 4096, 8192, True, pure=True)
    assert code == 0 and isinstance(packet, dict)
    assert hashlib.sha256(packet["value"].encode()).hexdigest() == (
        "99fc540f0be06f693927c2c49dce12dfff6d5cf948905bd258afd59bbdc6d86c"
    )
    work = packet["info"]["metrics"]["execution_metrics"]["construction"]
    assert dict(work["packed_diagonal_work"])["row_evaluations"] > 0


def test_installed_mixed_adic_can_refuse_from_two_terminal_cones() -> None:
    native = find_installed_interpreter("native")
    pure = find_installed_interpreter("pure")
    if native is None or pure is None:
        pytest.skip("requires native and pure wheels")
    cones = host_platform().darwin_arm
    fixture = Path(__file__).with_name("installed_native_cli_fixture.py")
    env = installed_environment()
    env.pop("NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY", None)

    def run(
        python: str, seed: int, bits: int, depth: int = 64
    ) -> tuple[tuple[int, str], Any]:
        answer = subprocess.run(
            [
                python,
                "-B",
                "-I",
                str(fixture),
                "c0-terminal",
                "2rev10",
                "--seed",
                str(seed),
                "--nth",
                str(depth),
                "--no-value",
                "--info",
                "arithmetic.modular",
                "--arithmetic-modular-kind",
                "mixed-adic",
                "--format",
                "json",
                "--max-state-bits",
                str(bits),
            ],
            env=env,
            capture_output=True,
            text=True,
            check=False,
            timeout=15,
        )
        assert answer.returncode in (0, 3), answer.stderr
        return (answer.returncode, answer.stdout), json.loads(
            answer.stderr.split("C0_TERMINAL ")[-1]
        )

    final = int("12" * 350)
    seed = final
    for _ in range(64):
        assert seed % 2 == 0 and seed % 20 != 0
        seed = int(str(seed // 2)[::-1])
        seed *= 10 if seed % 2 else 1
    for depth in (63, 64):
        literal = seed
        for _ in range(depth):
            literal = 2 * int(str(literal)[::-1])
        if depth == 64:
            assert literal == final
        terminal = str(literal)
        exact, pure_work = run(pure, seed, 4096, depth)
        result, native_work = run(native, seed, 4096, depth)
        assert pure_work == [[], 1]
        expected_work = [
            [
                [
                    len(terminal),
                    int(terminal[:2]),
                    int(terminal[-2:]),
                    depth * (3 * depth + 4),
                ]
            ],
            0,
        ]
        assert native_work == (expected_work if cones else pure_work)
        assert result == exact

    for source, bits, expected_calls in (
        (seed, seed.bit_length(), 0),
        (final, 4096, 1),
        (196, 4096, 0),
    ):
        result, work = run(native, source, bits)
        exact, _ = run(pure, source, bits)
        assert len(work[0]) == (expected_calls if cones else 0) and work[1] == 1
        assert result == exact
