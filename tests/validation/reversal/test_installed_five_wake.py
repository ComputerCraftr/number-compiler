"""Installed finite wake windows retain source clearance and exact fallbacks."""

import json
import subprocess
from itertools import pairwise
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.five_reverse_physical import mover_reissue_seed, physical_widths
from tests.support.installed_wheel_fixture import (
    fixture_command,
    installed_interpreter,
    run_installed_console,
)


def _width_totals(seed: int, ticks: int) -> dict[str, int]:
    widths = physical_widths(seed, ticks)
    changes = [after - before for before, after in pairwise(widths)]
    return {
        "width": widths[-1] - widths[0],
        "birth": sum(max(delta, 0) for delta in changes),
        "shrink": sum(max(-delta, 0) for delta in changes),
    }


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("enabled", (False, True))
def test_installed_five_wake_and_clearance(
    mode: Literal["native", "pure"],
    tmp_path: Path,
    enabled: bool,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    if enabled:
        monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_NATIVE", "1")
    else:
        monkeypatch.delenv(
            "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_NATIVE", raising=False
        )
    python = installed_interpreter(mode)
    for clearance, ticks, count, altered, suffix in (
        (23, 24, 25, False, "111"),
        (24, 24, 25, False, "111"),
        (25, 24, 25, False, "111"),
        (25, 24, 27, False, "111"),
        (25, 24, 25, True, "111"),
        (25, 24, 25, False, "11111"),
        (513, 256, 128, False, "111"),
    ):
        source = "512966670" + "3" * clearance + suffix
        if altered:
            source = source[:20] + "4" + source[21:]
        seed = int(source[::-1])
        literal = seed
        for _ in range(ticks):
            literal = 5 * int(str(literal)[::-1])
        result = run_installed_console(
            python,
            tmp_path,
            "5rev10",
            "--seed",
            str(seed),
            "--nth",
            str(ticks),
            "--info",
            "spatial.digit-band",
            "--info",
            "metrics",
            "--spatial-band-start",
            "0",
            "--spatial-band-count",
            str(count),
            "--no-value",
            "--format",
            "json",
            timeout=30,
        )
        info = json.loads(result.stdout)["info"]
        assert info["spatial.digit-band"]["digits"] == str(literal)[::-1][:count]
        metrics = info["metrics"]["execution_metrics"]["construction"]
        work = dict(metrics["reflected_strip_work"])
        admitted = clearance >= ticks + 1 and not altered
        hit = admitted and count <= (26 if ticks == 24 else 181)
        assert work.get("wake_band_hits", 0) == int(hit)
        assert work.get("wake_admissions", 0) == int(admitted)
        native_call = enabled and mode == "native" and clearance >= ticks + 1
        assert work.get("wake_native_precheck_digits", 0) == int(
            enabled and mode == "native"
        )
        assert work.get("wake_native_calls", 0) == int(native_call)
        if native_call:
            assert work["wake_native_source_digits"] == len(str(seed))
            assert work["wake_native_decimal_digits"] == len(str(seed))
            expected_output = count if hit and len(suffix) <= 4 else 0
            assert work.get("wake_native_output_digits", 0) == expected_output
            assert work.get("wake_native_check_digits", 0) == expected_output
            assert work.get("wake_native_band_hits", 0) == int(expected_output > 0)
        if admitted:
            assert work["contact_packed_digits"] == len(str(seed))
            assert work["wake_source_digits"] == clearance + 9
        if clearance == 23:
            assert info["spatial.digit-band"]["digits"][-1] == "5"


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_initial_wake_width(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    for prefix, shrink in (("100", 0), ("310", 1)):
        seed = int(prefix + "1" * 97 + ("512966670" + "3" * 31)[::-1])
        result = run_installed_console(
            python,
            tmp_path,
            "5rev10",
            "--seed",
            str(seed),
            "--nth",
            "4",
            "--max-steps",
            "6",
            "--info",
            "arithmetic.hasse",
            "--hasse-channel",
            "shrink",
            "--no-value",
            "--format",
            "json",
            timeout=30,
        )
        packet = json.loads(result.stdout)
        info = packet["info"]["arithmetic.hasse"]
        assert packet["value"] is None
        assert info["residue_mod9"] == shrink
        assert info["physical_admission_steps"] == 0
        assert info["source_port_layers"] == 4


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_five_wake_selected_width_route(
    mode: Literal["native", "pure"], tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    python = installed_interpreter(mode)
    head = "7" + "33516483" * 100
    seed = int(head + "1" * 25 + ("512966670" + "3" * 121)[::-1])
    altered_head = head[:10] + str((int(head[10]) + 1) % 10) + head[11:]
    altered = int(altered_head + "1" * 25 + ("512966670" + "3" * 121)[::-1])
    for ticks in (48, 96):
        totals = _width_totals(seed, ticks)
        births, shrinks = totals["birth"], totals["shrink"]
        expected = totals["width"] % 9
        for enabled, source, grammar in (
            (False, seed, False),
            (True, seed, False),
            (True, altered, False),
            (True, seed, True),
            (True, altered, True),
        ):
            grammar_flag = "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_GRAMMAR"
            monkeypatch.setenv(grammar_flag, str(int(grammar)))
            monkeypatch.setenv(
                "NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_REPEAT", str(int(enabled))
            )
            monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_NATIVE", "0")
            available = enabled and source == seed
            args = (
                "5rev10",
                "--seed",
                str(source),
                "--nth",
                str(ticks),
                "--max-steps",
                str(ticks + 12),
                "--max-state-bits",
                "8192",
                "--info",
                "arithmetic.hasse",
                "--hasse-channel",
                "width",
                "--no-value",
                "--format",
                "json",
            )
            result = run_installed_console(
                python, tmp_path, *args, expected=0 if available else 3
            )
            packet = json.loads(result.stdout)
            observation = packet["info"]["arithmetic.hasse"]
            assert packet["value"] is None
            if available:
                assert observation["residue_mod9"] == expected
                assert births and shrinks and (births - shrinks) % 9 == expected
                for channel, total in (("birth", births), ("shrink", shrinks)):
                    request = tuple(
                        channel if part == "width" else part for part in args
                    )
                    event = run_installed_console(python, tmp_path, *request)
                    info = json.loads(event.stdout)["info"]["arithmetic.hasse"]
                    assert info["residue_mod9"] == total % 9
                    assert info["physical_admission_digits"] == len(str(seed))
                assert observation["physical_admission_digits"] == len(str(seed))
            else:
                assert observation["status"] == "unavailable"
            env = installed_environment()
            env[grammar_flag] = str(int(grammar))
            env["NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_REPEAT"] = str(int(enabled))
            env["NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_NATIVE"] = "0"
            process = subprocess.run(
                fixture_command(
                    python,
                    Path(__file__).with_name("installed_five_wake_fixture.py"),
                    str(source),
                    str(ticks),
                ),
                cwd=tmp_path,
                env=env,
                capture_output=True,
                text=True,
                timeout=30,
                check=True,
            )
            report = json.loads(process.stdout)
            assert report["before"] == report["after"]
            calls = report["calls"]
            if grammar and available:
                assert not any(calls.values())
                assert report["residue"] == expected
                assert report["layers"] == 12 and report["joins"] == 40
                assert len(report["issued"]) == 1
                halo, work = report["issued"][0]
                assert halo == ticks + 4 and 0 < work < 10000
            elif not enabled:
                assert calls == {"producer": 0, "comparisons": 0, "comparison_work": 0}
                assert report["wake_admissions"] == 0
            else:
                assert calls["producer"] == 1
                assert calls["comparisons"] == (2 if available else 1)
                assert 0 < calls["comparison_work"] < 10000
                assert report["packed_digits"] == len(str(seed))
                assert report["wake_digits"] == 130 and report["wake_admissions"] == 1
                assert 0 < report["transitions"] < 10000 and 0 < report["cones"] < 10000
                if available:
                    assert report["residue"] == expected and report[
                        "source_width"
                    ] == len(str(seed))
                    assert report["layers"] == 12 and report["joins"] == 40
                    assert report["issued"] == [[ticks + 4, calls["comparison_work"]]]
                else:
                    assert report["residue"] is None and report["joins"] == 0
                    assert not report["issued"]


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_mover_supplies_selected_width(
    mode: Literal["native", "pure"], tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    python = installed_interpreter(mode)
    head = "7" + "33516483" * 50

    def source(blocks: int, seam: str = "", *, altered: bool = False) -> int:
        actual_head = head
        if altered:
            actual_head = head[:10] + str((int(head[10]) + 1) % 10) + head[11:]
        low = "512966670" + "3" * 25 + "2970" * blocks + seam + "1" * 25
        return int((low + actual_head[::-1])[::-1])

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_REPEAT", "1")
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_GRAMMAR", "1")
    for blocks, seam, altered, available in (
        (24, "", False, True),
        (23, "502", False, True),
        (20, "000", False, True),
        (18, "000", False, True),
        (17, "202", False, False),
        (18, "000", True, False),
    ):
        seed = source(blocks, seam, altered=altered)
        totals = _width_totals(seed, 36)
        for channel, total in totals.items():
            result = run_installed_console(
                python,
                tmp_path,
                "5rev10",
                "--seed",
                str(seed),
                "--nth",
                "36",
                "--max-steps",
                "48",
                "--max-state-bits",
                "8192",
                "--info",
                "arithmetic.hasse",
                "--hasse-channel",
                channel,
                "--no-value",
                "--format",
                "json",
                expected=0 if available else 3,
            )
            info = json.loads(result.stdout)["info"]["arithmetic.hasse"]
            if available:
                assert info["residue_mod9"] == total % 9
                assert info["physical_admission_digits"] == len(str(seed))
            else:
                assert info["status"] == "unavailable"
        env = installed_environment()
        env["NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_REPEAT"] = "1"
        env["NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_GRAMMAR"] = "1"
        env["NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_NATIVE"] = "0"
        process = subprocess.run(
            fixture_command(
                python,
                Path(__file__).with_name("installed_five_wake_fixture.py"),
                str(seed),
                "36",
            ),
            cwd=tmp_path,
            env=env,
            capture_output=True,
            text=True,
            timeout=30,
            check=True,
        )
        report = json.loads(process.stdout)
        assert report["before"] == report["after"]
        assert not any(report["calls"].values())
        assert report["packed_digits"] == len(str(seed))
        # The finite issuer scans and charges every acquired supplier block.
        assert report["contact_digits"] == 9 + 25 + 4 * blocks
        if blocks < 18:
            # The short supply now attempts a separately metered physical reissue.
            assert report["mover_reissue_work"] > 0
        else:
            assert report["mover_reissue_work"] == 0
        if available:
            assert report["residue"] == totals["width"] % 9
            assert report["layers"] == 12 and report["joins"] == 40
            assert len(report["issued"]) == 1
            assert report["issued"][0][0] == 40
            assert report["transitions"] == 0
        else:
            assert report["residue"] is None and not report["issued"]
            assert report["joins"] == 0
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_GRAMMAR", "0")
    for disabled_seed in (source(24), source(18, "000")):
        disabled = run_installed_console(
            python,
            tmp_path,
            "5rev10",
            "--seed",
            str(disabled_seed),
            "--nth",
            "36",
            "--max-steps",
            "48",
            "--max-state-bits",
            "8192",
            "--info",
            "arithmetic.hasse",
            "--hasse-channel",
            "width",
            "--no-value",
            "--format",
            "json",
            expected=3,
        )
        assert (
            json.loads(disabled.stdout)["info"]["arithmetic.hasse"]["status"]
            == "unavailable"
        )


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("ticks", (36, 40))
@pytest.mark.parametrize("good", (True, False))
def test_installed_mover_reissue_keeps_source_and_caps(
    mode: Literal["native", "pure"],
    ticks: int,
    good: bool,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    seed = mover_reissue_seed(good=good)
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_REPEAT", "1")
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_GRAMMAR", "1")
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_FIVE_WAKE_NATIVE", "0")
    python = installed_interpreter(mode)
    widths = physical_widths(seed, ticks)
    expected = (
        sum(
            widths[i + 1] - widths[i] for i in range(ticks) if i & 2 == 2 and i & 8 == 0
        )
        % 9
    )
    result = run_installed_console(
        python,
        tmp_path,
        "5rev10",
        "--seed",
        str(seed),
        "--nth",
        str(ticks),
        "--max-steps",
        str(ticks + 12),
        "--max-state-bits",
        "8192",
        "--info",
        "arithmetic.hasse",
        "--hasse-mask",
        "2",
        "--cartier-forbidden",
        "8",
        "--hasse-channel",
        "width",
        "--no-value",
        "--format",
        "json",
        expected=0 if good else 3,
    )
    observation = json.loads(result.stdout)["info"]["arithmetic.hasse"]
    if good:
        assert observation["residue_mod9"] == expected
    else:
        assert observation["status"] == "unavailable"
    process = subprocess.run(
        fixture_command(
            python,
            Path(__file__).with_name("installed_five_wake_fixture.py"),
            "--reissue",
            str(seed),
            str(ticks),
        ),
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        timeout=30,
        check=True,
    )
    report = json.loads(process.stdout)
    assert report["residue"] == (expected if good else None)
    assert report["before"] == report["after"]
    assert report["calls"] == 1
    assert 0 < report["work"] < 30000
    assert report["meters"] == [report["work"]]
    assert report["state_refused"] is True
    assert report["work_refused"] is True
    assert 0 < report["cap_work"] < 30000
    physical = seed
    for _ in range(12):
        physical = 5 * int(str(physical)[::-1])
    count = 24 + 2 * (ticks // 2 - 17) + 1
    digits = tuple(map(int, str(physical)[::-1]))
    assert report["band"] == list(digits[86 : 86 + count])
