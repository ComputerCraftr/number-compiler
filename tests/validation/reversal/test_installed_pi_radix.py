"""Installed CLI windows retain source valuation for exact pi offsets."""

import json
import subprocess
import sys
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.api.test_xor_real import pi_radix_reference
from tests.support.installed_wheel_fixture import (
    console_command,
    find_installed_interpreter,
    fixture_command,
    installed_interpreter,
)

pytestmark = pytest.mark.validation


def assert_integer_part(
    digits: list[int], start: int, radix: int, expected: int
) -> None:
    """Check the units-aligned whole value, including every significant digit."""
    assert start <= 0 < start + len(digits)
    value = 0
    for digit in digits[: 1 - start]:
        value = radix * value + digit
    assert value == expected


def measured_window(
    python: str,
    cwd: Path,
    mode: str,
    *args: str,
    enabled: bool = True,
    eligible: bool = True,
    pi_source: bool = True,
    real_source: bool = False,
) -> subprocess.CompletedProcess[str]:
    env = installed_environment()
    env["NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW"] = str(int(enabled))
    env["NUMBER_COMPILER_EXPERIMENTAL_OPEN_H"] = "0"
    fixture = Path(__file__).with_name("installed_native_cli_fixture.py")
    result = subprocess.run(
        fixture_command(python, fixture, "certified-window", *args),
        cwd=cwd,
        env=env,
        capture_output=True,
        text=True,
        timeout=30,
        check=True,
    )
    (work,) = (
        json.loads(line.removeprefix("RADIX_WORK "))
        for line in result.stderr.splitlines()
        if line.startswith("RADIX_WORK ")
    )
    expected = int(
        mode == "native" and enabled and eligible and sys.byteorder == "little"
    )
    assert work == dict(
        floors=1,
        entries=expected,
        pi_entries=expected if pi_source else 0,
        real_entries=expected if real_source else 0,
        accepted=expected,
        local=0,
    )
    return result


@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("family", ("2rev10", "5rev10"))
@pytest.mark.parametrize(
    ("ticks", "start", "count", "eligible"),
    ((2, 0, 8, True), (2, 60, 8, False), (4, 0, 8, True), (2, -20, 5, False)),
)
def test_installed_pi_window_admission_and_fallback(
    mode: Literal["native", "pure"],
    family: str,
    ticks: int,
    start: int,
    count: int,
    eligible: bool,
    tmp_path: Path,
) -> None:
    python = find_installed_interpreter(mode)
    if python is None:
        pytest.skip("set the appropriate installed wheel interpreter")
    args = (
        family,
        "--seed",
        "120+pi",
        "--nth",
        str(ticks),
        "--format",
        "json",
        "--spatial-band-start",
        str(start),
        "--spatial-band-count",
        str(count),
    )
    off = measured_window(
        python, tmp_path, mode, *args, enabled=False, eligible=eligible
    )
    on = measured_window(python, tmp_path, mode, *args, enabled=True, eligible=eligible)
    assert json.loads(on.stdout) == json.loads(off.stdout)
    digits = json.loads(on.stdout)["info"]["spatial.digit-band"]["digits"]
    if ticks == 2 and start >= 0:
        assert digits == pi_radix_reference(10, int(family[0]), start, count)
    elif start < 0:
        assert digits == [0] * count


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_pi_radix_windows(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = find_installed_interpreter(mode)
    if python is None:
        pytest.skip("set the appropriate installed wheel interpreter")
    env = installed_environment()
    env["NUMBER_COMPILER_EXPERIMENTAL_OPEN_H"] = "1"
    for family, radix, expected_120, expected_997 in (
        ("2rev10", 10, 492, 4000),
        ("5rev10", 10, 2533, 25002),
        ("2rev6", 6, 60, 978),
        ("3rev6", 6, 354, 565),
        ("2rev14", 14, 74, 4000),
    ):
        multiplier = int(family[0])
        for offset in (120, 997):
            result = measured_window(
                python,
                tmp_path,
                mode,
                family,
                "--seed",
                f"{offset}+pi",
                "--nth",
                "2",
                "--format",
                "json",
            )
            packet = json.loads(result.stdout)
            assert packet["family"] == family and packet["output_base"] == radix
            band = packet["info"]["spatial.digit-band"]
            start, digits = band["start"], band["digits"]
            assert band["coordinate"] == "radix_relative_left_to_right"
            assert start < 0 and start + len(digits) == 17
            assert digits == pi_radix_reference(
                radix, multiplier, start, len(digits), offset
            )
            expected = expected_120 if offset == 120 else expected_997
            assert_integer_part(digits, start, radix, expected)
            if offset == 120:
                explicit = subprocess.run(
                    console_command(
                        python,
                        family,
                        "--seed",
                        f"{offset}+pi",
                        "--nth",
                        "2",
                        "--format",
                        "json",
                        "--spatial-band-start",
                        "0",
                        "--spatial-band-count",
                        "8",
                    ),
                    cwd=tmp_path,
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=30,
                    check=True,
                )
                selected = json.loads(explicit.stdout)["info"]["spatial.digit-band"]
                assert selected["start"] == 0
                assert selected["coordinate"] == "radix_relative_left_to_right"
                assert selected["digits"] == pi_radix_reference(
                    radix, multiplier, 0, 8, offset
                )
            if family in ("2rev6", "3rev6") and offset == 120:
                args = [
                    family,
                    "--seed",
                    "120+pi",
                    "--nth",
                    "2",
                    "--format",
                    "json",
                    "--spatial-band-start",
                    "0",
                    "--spatial-band-count",
                    "3",
                    "--max-output-bits",
                ]
                for cap in (8, 9):
                    bounded = subprocess.run(
                        console_command(python, *args, str(cap)),
                        cwd=tmp_path,
                        env=env,
                        capture_output=True,
                        text=True,
                        timeout=30,
                        check=False,
                    )
                    packet = json.loads(bounded.stdout)
                    if cap == 8:
                        assert bounded.returncode == 2
                        assert packet["status"] == "budget_exhausted"
                    else:
                        assert bounded.returncode == 0
                        assert packet["info"]["spatial.digit-band"][
                            "digits"
                        ] == pi_radix_reference(radix, multiplier, 0, 3, offset)
            if family == "5rev10" and offset == 997:
                assert "".join(map(str, digits[1 - start :])) == "5378709381499458"
                first = next(index for index, digit in enumerate(digits) if digit)
                truncated = digits[first + 1 :]
                shifted_start = start + first + 1
                assert_integer_part(truncated, shifted_start, radix, 5002)
                with pytest.raises(AssertionError):
                    assert_integer_part(truncated, shifted_start, radix, expected)


@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize(
    ("family", "radix", "expected_start", "whole_below", "whole_above"),
    (
        ("2rev10", 10, -11, 1798, 4000),
        ("5rev10", 10, -11, 2999, 25002),
        ("2rev6", 6, -9, 358, 864),
        ("3rev6", 6, -9, 430, 1944),
        ("2rev14", 14, -13, 5094, 10976),
    ),
)
def test_installed_pi_anchor_crosses_three_digit_width(
    mode: Literal["native", "pure"],
    family: str,
    radix: int,
    expected_start: int,
    whole_below: int,
    whole_above: int,
    tmp_path: Path,
) -> None:
    python = find_installed_interpreter(mode)
    if python is None:
        pytest.skip("set the appropriate installed wheel interpreter")
    for offset in (radix**3 - 4, radix**3 - 3):
        result = measured_window(
            python,
            tmp_path,
            mode,
            family,
            "--seed",
            f"{offset}+pi",
            "--nth",
            "2",
            "--format",
            "json",
        )
        band = json.loads(result.stdout)["info"]["spatial.digit-band"]
        assert band["digits"] == pi_radix_reference(
            radix, int(family[0]), band["start"], len(band["digits"]), offset
        )
        assert band["start"] == expected_start
        assert band["start"] + len(band["digits"]) == 17
        expected_whole = whole_below if offset == radix**3 - 4 else whole_above
        assert_integer_part(band["digits"], band["start"], radix, expected_whole)


@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("family", ("xor2rev8", "xor3rev8"))
def test_installed_xor_pi_anchor_crosses_three_digit_width(
    mode: Literal["native", "pure"], family: str, tmp_path: Path
) -> None:
    from tests.api.test_xor_fixed_marker_band import finite_sheet_reference
    from tests.api.test_xor_real import octal_window_reference_source

    python = find_installed_interpreter(mode)
    if python is None:
        pytest.skip("set the appropriate installed wheel interpreter")
    pi_lower = octal_window_reference_source("120+pi") - 120
    fixture = Path(__file__).with_name("installed_xor_rational_query_fixture.py")
    env = installed_environment()
    env["NUMBER_COMPILER_EXPERIMENTAL_XOR_PI_QUERY"] = "1"
    for offset in (8**3 - 4, 8**3 - 3):
        result = subprocess.run(
            fixture_command(
                python,
                fixture,
                "--traced-pi-child",
                family,
                "--seed",
                f"{offset}+pi",
                "--nth",
                "2",
                "--spatial-band-start",
                "-4",
                "--spatial-band-count",
                "8",
                "--format",
                "json",
            ),
            cwd=tmp_path,
            env=env,
            capture_output=True,
            text=True,
            timeout=30,
            check=True,
        )
        band = json.loads(result.stdout)["info"]["spatial.digit-band"]
        expected = finite_sheet_reference(offset + pi_lower, int(family[3]), -3, 8)
        assert band["start"] == -4
        assert band["digits"] == list(reversed(expected))
        counts = json.loads(result.stderr.splitlines()[-1])
        assert counts["native"] == 0 and counts["checks"] == 1


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_pi_source_refuses_before_native_entry(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = find_installed_interpreter(mode)
    if python is None:
        pytest.skip("set the appropriate installed wheel interpreter")
    fixture = Path(__file__).with_name("installed_native_cli_fixture.py")
    env = installed_environment()
    env["NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW"] = "1"
    result = subprocess.run(
        fixture_command(
            python,
            fixture,
            "certified-window",
            "5rev10",
            "--seed",
            "120+pi",
            "--nth",
            "2",
            "--spatial-band-start",
            "0",
            "--spatial-band-count",
            "8",
            "--max-radix-work",
            "1",
            "--format",
            "json",
        ),
        cwd=tmp_path,
        env=env,
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
    )
    assert result.returncode == 2
    assert json.loads(result.stdout)["status"] == "budget_exhausted"
    (work,) = (
        json.loads(line.removeprefix("RADIX_WORK "))
        for line in result.stderr.splitlines()
        if line.startswith("RADIX_WORK ")
    )
    assert work["entries"] == work["pi_entries"] == 0


def test_installed_pi_source_rejects_tampered_native_cost(tmp_path: Path) -> None:
    python = find_installed_interpreter("native")
    if python is None:
        pytest.skip("set the native installed wheel interpreter")
    fixture = Path(__file__).with_name("installed_native_cli_fixture.py")
    env = installed_environment()
    env["NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW"] = "1"
    result = subprocess.run(
        fixture_command(
            python,
            fixture,
            "certified-window",
            "--tamper-pi-source",
            "5rev10",
            "--seed",
            "120+pi",
            "--nth",
            "2",
            "--spatial-band-start",
            "0",
            "--spatial-band-count",
            "8",
            "--format",
            "json",
        ),
        cwd=tmp_path,
        env=env,
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
    )
    assert result.returncode != 0
    assert result.stdout == ""
    assert "invalid native pi source work" in result.stderr
    (work,) = (
        json.loads(line.removeprefix("RADIX_WORK "))
        for line in result.stderr.splitlines()
        if line.startswith("RADIX_WORK ")
    )
    assert work["pi_entries"] == 1 and work["accepted"] == 0


@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("family", ("2rev10", "5rev10", "2rev6", "3rev6", "2rev14"))
@pytest.mark.parametrize("seed", ("e", "120+e", "phi"))
def test_installed_shared_real_source_window(
    mode: Literal["native", "pure"], family: str, seed: str, tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    args = (
        family,
        "--seed",
        seed,
        "--nth",
        "4",
        "--format",
        "json",
        "--spatial-band-start",
        "0",
        "--spatial-band-count",
        "6",
    )
    off = measured_window(
        python, tmp_path, mode, *args, enabled=False, pi_source=False, real_source=True
    )
    on = measured_window(
        python, tmp_path, mode, *args, enabled=True, pi_source=False, real_source=True
    )
    assert json.loads(on.stdout) == json.loads(off.stdout)


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_pi_mixed_zero_halo_keeps_source_and_action(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = find_installed_interpreter(mode)
    if python is None:
        pytest.fail(f"missing configured installed {mode} wheel interpreter")
    # 3 < pi < 4 gives floor(173 + pi) = 176. At exponent zero the
    # 96-cell input for the first case is 93 zeroes followed by 1,7,6;
    # the 12-tick case acquires five more source digits before cropping.
    cases = (
        (2, -94, 94, [0] * 91 + [2, 7, 6]),
        (12, -84, 84, [0] * 80 + [3, 4, 5, 5]),
        (64, -63, 32, [0] * 32),
    )
    for ticks, start, count, expected in cases:
        args = (
            "5rev10",
            "--seed",
            "173+pi",
            "--nth",
            str(ticks),
            "--max-steps",
            "64",
            "--max-radix-work",
            "200000",
            "--format",
            "json",
            "--spatial-band-start",
            str(start),
            "--spatial-band-count",
            str(count),
        )
        off = measured_window(python, tmp_path, mode, *args, enabled=False)
        controls = (
            ("--check-native-sparse",) if mode == "native" and ticks == 64 else ()
        )
        try:
            on = measured_window(python, tmp_path, mode, *controls, *args, enabled=True)
        except subprocess.CalledProcessError as error:
            if "SPARSE_WINDOW_MISSING" in (error.stderr or ""):
                pytest.fail("installed native checked radix window is unavailable")
            raise
        assert json.loads(on.stdout) == json.loads(off.stdout)
        if controls:
            (sparse,) = (
                json.loads(line.removeprefix("SPARSE_WINDOW "))
                for line in on.stderr.splitlines()
                if line.startswith("SPARSE_WINDOW ")
            )
            assert sparse == {"compact_pairs": 64, "full_pairs": 1008}
        band = json.loads(on.stdout)["info"]["spatial.digit-band"]
        assert band["start"] == start and band["digits"] == expected
