"""Installed native and pure XOR fixed-marker CLI and witness checks."""

import json
import subprocess
from functools import partial
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import (
    find_installed_interpreter,
    fixture_command,
    run_installed_console,
)

pytestmark = pytest.mark.validation


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_checked_band_and_refusals(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = find_installed_interpreter(mode)
    if python is None:
        pytest.skip("set the appropriate installed wheel interpreter")
    cli = partial(run_installed_console, python, tmp_path)

    for family, seed, start, count, digits in (
        ("xor2rev8", "8/7", "-2", "3", [5, 5, 5]),
        ("xor2rev8", "sqrt(2)", "-2", "6", [2, 6, 4, 0, 0, 0]),
        ("xor3rev8", "1/7", "0", "6", [7, 0, 0, 0, 0, 0]),
        ("xor2rev8", "2/3", "-2", "6", [0, 0, 0, 0, 0, 0]),
    ):
        result = cli(
            family,
            "--seed",
            seed,
            "--nth",
            "2",
            "--spatial-band-start",
            str(-(int(start) + int(count) - 1)),
            "--spatial-band-count",
            count,
            "--format",
            "json",
            expected=0,
        )
        packet = json.loads(result.stdout)
        band = packet["info"]["spatial.digit-band"]
        assert band["start"] == -(int(start) + int(count) - 1)
        assert band["digits"] == list(reversed(digits))
    for seed in ("1/3", "2/3", "1/6"):
        cli(
            "xor3rev8",
            "--seed",
            seed,
            "--nth",
            "2",
            "--spatial-band-start",
            "-2",
            "--spatial-band-count",
            "3",
            "--format",
            "json",
            expected=2,
        )
    ordinary = cli(
        "xor2rev8", "--seed", "1/7", "--nth", "2", "--format", "json", expected=0
    )
    assert json.loads(ordinary.stdout)["scope"] == "two_step_octal_real_digit_oracle"
    # A normalized finite result does not yet authorize re-anchoring a real
    # sheet for later iterations; integer seeds retain dynamic-width dispatch.
    cli("xor2rev8", "--seed", "1/7", "--nth", "4", "--format", "json", expected=2)
    integer_run = cli(
        "xor2rev8", "--seed", "0", "--nth", "2", "--format", "json", expected=0
    )
    assert (
        json.loads(integer_run.stdout).get("scope")
        != "two_step_octal_real_digit_oracle"
    )
    for family, integer, fraction in (
        ("xor2rev8", 277, "551633205051367512517517"),
        ("xor3rev8", 3751, "400656605402166551234270"),
    ):
        actual = cli(
            family, "--seed", "120+pi", "--nth", "2", "--format", "json", expected=0
        )
        packet = json.loads(actual.stdout)
        assert int(packet["integer_component"]) == integer
        assert int(packet["floor"]) == integer
        assert packet["fractional_octal"] == fraction
        assert packet["high_support_certified"] is True
    cli(
        "xor2rev8",
        "--seed",
        "120+pi",
        "--nth",
        "2",
        "--xor-cut-places",
        "2",
        "--format",
        "json",
        expected=2,
    )
    cli(
        "xor2rev8",
        "--seed",
        "1/7",
        "--nth",
        "1",
        "--spatial-band-start",
        "-2",
        "--spatial-band-count",
        "3",
        "--format",
        "json",
        expected=2,
    )
    budget = cli(
        "xor2rev8",
        "--seed",
        "sqrt(2)",
        "--nth",
        "2",
        "--spatial-band-start",
        "-2",
        "--spatial-band-count",
        "3",
        "--format",
        "json",
        "--xor-max-cut-work",
        "1",
        expected=2,
    )
    assert json.loads(budget.stdout)["status"] == "budget_exhausted"
    # Perfect-power root spellings must use the same exact rational source.
    packets: list[dict[str, object]] = []
    for seed in ("2/7", "sqrt(4/49)", "root(3,8/343)"):
        result = cli(
            "xor2rev8",
            "--seed",
            seed,
            "--nth",
            "2",
            "--spatial-band-start",
            "-3",
            "--spatial-band-count",
            "6",
            "--format",
            "json",
            expected=0,
        )
        packets.append(json.loads(result.stdout))
    assert packets[0] == packets[1] == packets[2]

    # Integer dynamic-width execution and the finite-cut extension stay distinct.
    for seed, width in (("1/8", 0), ("63/8", 1), ("65/8", 2), ("513/8", 3)):
        boundary = cli(
            "xor2rev8",
            "--seed",
            seed,
            "--nth",
            "2",
            "--spatial-band-start=-1",
            "--spatial-band-count",
            "3",
            "--format",
            "json",
            expected=0,
        )
        from fractions import Fraction

        from tests.api.test_xor_fixed_marker_band import finite_sheet_reference

        band = json.loads(boundary.stdout)["info"]["spatial.digit-band"]
        assert band["start"] == -1
        assert band["digits"] == list(
            reversed(finite_sheet_reference(Fraction(seed), 2, -1, 3))
        )
        assert (
            int(Fraction(seed)) and (int(Fraction(seed)).bit_length() + 2) // 3
        ) == width

    carry_args = (
        "xor2rev8",
        "--seed",
        "1/13",
        "--nth",
        "2",
        "--spatial-band-start=1",
        "--spatial-band-count",
        "2",
        "--format",
        "json",
    )
    refused = cli(*carry_args, "--xor-tail-limit", "2", expected=2)
    assert json.loads(refused.stdout)["status"] == "budget_exhausted"
    recovered = cli(*carry_args, "--xor-tail-limit", "3", expected=0)
    recovered_band = json.loads(recovered.stdout)["info"]["spatial.digit-band"]
    assert recovered_band["start"] == 1 and len(recovered_band["digits"]) == 2
    cli(*carry_args, "--max-state-bits", "4", expected=2)
    cli(
        "xor2rev8",
        "--seed",
        "1/7",
        "--nth",
        "2",
        "--spatial-band-start",
        "-128",
        "--spatial-band-count",
        "129",
        "--format",
        "json",
        expected=2,
    )
    integer_three = cli(
        "xor3rev8",
        "--seed",
        "2",
        "--nth",
        "2",
        "--xor-cut-places",
        "0",
        "--format",
        "json",
        expected=0,
    )
    three_packet = json.loads(integer_three.stdout)
    assert [
        int(three_packet[key])
        for key in ("source_integer", "first_integer", "second_integer")
    ] == [2, 4, 8]

    cli("xor2rev8", "--seed", "2", "--nth", "2", "--format", "json", expected=0)
    integer_cut = cli(
        "xor2rev8",
        "--seed",
        "2",
        "--nth",
        "2",
        "--xor-cut-places",
        "0",
        "--format",
        "json",
        expected=0,
    )
    cut_packet = json.loads(integer_cut.stdout)
    assert cut_packet["scope"] == "source_authenticated_finite_cut_only"
    assert [
        int(cut_packet[key])
        for key in ("source_integer", "first_integer", "second_integer")
    ] == [2, 6, 10]
    cli(
        "xor2rev8",
        "--seed",
        "2",
        "--nth",
        "2",
        "--spatial-band-start",
        "0",
        "--spatial-band-count",
        "1",
        "--format",
        "json",
        expected=2,
    )
    for seed in ("-1/7", "sqrt(-2)"):
        cli(
            "xor2rev8",
            f"--seed={seed}",
            "--nth",
            "2",
            "--spatial-band-start",
            "0",
            "--spatial-band-count",
            "1",
            "--format",
            "json",
            expected=2,
        )
    # Finite-cut admission records the ambiguous side without claiming an infinite sheet.
    ambiguous = cli(
        "xor3rev8",
        "--seed",
        "2/3",
        "--nth",
        "2",
        "--xor-cut-places",
        "2",
        "--xor-allow-ambiguous",
        "--format",
        "json",
        expected=0,
    )
    packet = json.loads(ambiguous.stdout)
    assert packet["alternate_carry"] is not None
    assert packet["reflected_infinite_sheet_authenticated"] is False

    fixture = Path(__file__).with_name("installed_xor_fixed_witness_fixture.py")
    process = subprocess.run(
        fixture_command(python, fixture),
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        timeout=30,
        check=True,
    )
    assert json.loads(process.stdout) == {
        "checked_witness": True,
        "tamper_rejected": True,
    }


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_fixed_marker_native_word_route(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = find_installed_interpreter(mode)
    if python is None:
        pytest.skip("set the appropriate installed wheel interpreter")
    fixture = Path(__file__).with_name("installed_xor_fixed_native_fixture.py")
    result = subprocess.run(
        fixture_command(python, fixture),
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
    )
    assert result.returncode == 0, result
    assert f"native_calls={8 if mode == 'native' else 0}" in result.stdout
