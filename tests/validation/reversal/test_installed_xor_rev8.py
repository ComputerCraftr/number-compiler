"""Run both registered octal families through isolated wheel entry points."""

import json
import subprocess
from pathlib import Path
from typing import Literal, cast

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.sequences.xor_rev8.literal import xor_oct_step
from tests.support.installed_wheel_fixture import (
    console_command,
    fixture_command,
    installed_interpreter,
    module_command,
)


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("pure", "native"))
def test_installed_xor_rev8(mode: Literal["native", "pure"], tmp_path: Path) -> None:
    python = installed_interpreter(mode)
    commands = {"xor2rev8": ("175", "5"), "xor3rev8": ("13", "3")}
    for launch in (console_command, module_command):
        help_result = subprocess.run(
            launch(python, "--list-families"),
            env=installed_environment(),
            cwd=tmp_path,
            capture_output=True,
            text=True,
            timeout=10,
            check=True,
        )
        for family, (exact, units) in commands.items():
            assert f"{family}: --nth N" in help_result.stdout
            plain = subprocess.run(
                launch(
                    python, family, "--seed", "1", "--nth", "4", "--output-base", "8"
                ),
                env=installed_environment(),
                cwd=tmp_path,
                capture_output=True,
                text=True,
                timeout=10,
                check=True,
            )
            assert plain.stdout.strip() == exact
            band = subprocess.run(
                launch(
                    python,
                    family,
                    "--seed",
                    "1",
                    "--nth-power10",
                    "100",
                    "--no-value",
                    "--info",
                    "spatial.digit-band",
                    "--info",
                    "metrics",
                    "--max-fallback-steps",
                    "0",
                    "--format",
                    "json",
                ),
                env=installed_environment(),
                cwd=tmp_path,
                capture_output=True,
                text=True,
                timeout=10,
                check=True,
            )
            packet = json.loads(band.stdout)
            assert packet["index"] == {"encoding": "power10", "exponent": 100}
            assert packet["value"] is None
            result = packet["info"]["spatial.digit-band"]
            assert (result["digits"], result["radix"], result["order"]) == (
                units,
                8,
                "units-first",
            )
            work = dict(
                packet["info"]["metrics"]["execution_metrics"]["construction"][
                    "xor_rev8_work"
                ]
            )
            assert (
                not {"literal_steps", "cartier_endpoints", "translation_value_builds"}
                & work.keys()
            )
        dense_query = (
            "xor3rev8",
            "--seed",
            "3",
            "--no-value",
            "--info",
            "spatial.digit-band",
            "--spatial-band-start",
            "479",
            "--spatial-band-count",
            "2",
            "--format",
            "json",
        )
        dense = subprocess.run(
            launch(python, *dense_query, "--nth", "823"),
            env=installed_environment(),
            cwd=tmp_path,
            capture_output=True,
            text=True,
            timeout=10,
            check=True,
        )
        assert json.loads(dense.stdout)["info"]["spatial.digit-band"]["digits"] == "50"
    fixture = Path(__file__).with_name("xor_rev8_installed_fixture.py")
    subprocess.run(
        fixture_command(python, fixture),
        env=installed_environment(),
        cwd=tmp_path,
        timeout=10,
        check=True,
    )


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_xor_spatial_bands(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    seed = int(("701234567" + "76525243" * 96 + "525217257")[::-1], 8)
    env = installed_environment()
    env["NUMBER_COMPILER_ENABLE_XOR_REV8_SPATIAL"] = "1"
    for launch, multiplier in ((console_command, 2), (module_command, 3)):
        command = launch(
            python,
            f"xor{multiplier}rev8",
            "--seed",
            str(seed),
            "--nth",
            "8",
            "--no-value",
            "--info",
            "spatial.digit-band",
            "--info",
            "metrics",
            "--spatial-band-start",
            "210",
            "--spatial-band-count",
            "24",
            "--format",
            "json",
        )
        result = subprocess.run(
            command,
            env=env,
            cwd=tmp_path,
            capture_output=True,
            text=True,
            timeout=10,
            check=True,
        )
        value = seed
        for _ in range(8):
            value = xor_oct_step(value, multiplier)
        packet = json.loads(result.stdout)
        assert packet["value"] is None
        assert (
            packet["info"]["spatial.digit-band"]["digits"]
            == format(value, "o")[::-1][210:234]
        )
        work = dict(
            packet["info"]["metrics"]["execution_metrics"]["construction"][
                "xor_rev8_work"
            ]
        )
        assert work["spatial_physical_rows"] == 8
        assert work["spatial_paired_columns"] < 786
        assert work["spatial_retained_child_joins"] > 0
        assert "literal_steps" not in work and "spatial_endpoint_builds" not in work


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("pure", "native"))
def test_installed_xor_three_contact_dispatch(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    width, moving = 640, 8
    digits = ["0"] * width
    digits[0], digits[moving] = "1", "6"
    for station in (19, 53, 91, 111):
        digits[station] = "1"
    seed = int("".join(digits), 8)
    python = installed_interpreter(mode)
    for launch, tick, start in (
        (console_command, 109, 105),
        (module_command, 110, 575),
    ):
        result = subprocess.run(
            launch(
                python,
                "xor3rev8",
                "--seed",
                str(seed),
                "--nth",
                str(tick),
                "--no-value",
                "--info",
                "spatial.digit-band",
                "--info",
                "metrics",
                "--spatial-band-start",
                str(start),
                "--spatial-band-count",
                "16",
                "--max-fallback-steps",
                "0",
                "--format",
                "json",
            ),
            env=installed_environment(),
            cwd=tmp_path,
            capture_output=True,
            text=True,
            check=True,
            timeout=10,
        )
        packet = json.loads(result.stdout)
        value = seed
        for _ in range(tick):
            value = xor_oct_step(value, 3)
        assert packet["value"] is None
        assert (
            packet["info"]["spatial.digit-band"]["digits"]
            == format(value, "o")[::-1][start : start + 16]
        )
        work = dict(
            packet["info"]["metrics"]["execution_metrics"]["construction"][
                "xor_rev8_work"
            ]
        )
        assert (
            work["contact_source_digits"] == 112 and work["contact_band_digits"] == 16
        )
        assert (
            not {
                "literal_steps",
                "literal_endpoints",
                "spatial_physical_rows",
                "contact_endpoints",
            }
            & work.keys()
        )


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("pure", "native"))
def test_installed_multi_contact_reads_without_replay(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    width, tick = 640, 110
    word = ["0"] * width
    word[0] = "1"
    for moving in (8, 13, 21):
        word[moving] = "6"
    for station in (32, 36, 40, 53, 91, 111):
        word[station] = "1"
    seed = int("".join(word), 8)
    value = seed
    for _ in range(tick):
        value = xor_oct_step(value, 3)
    start, count = 105, 32
    result = subprocess.run(
        console_command(
            installed_interpreter(mode),
            "xor3rev8",
            "--seed",
            str(seed),
            "--nth",
            str(tick),
            "--no-value",
            "--info",
            "spatial.digit-band",
            "--info",
            "metrics",
            "--spatial-band-start",
            str(start),
            "--spatial-band-count",
            str(count),
            "--max-fallback-steps",
            "0",
            "--format",
            "json",
        ),
        env=installed_environment(),
        cwd=tmp_path,
        capture_output=True,
        text=True,
        check=True,
        timeout=10,
    )
    packet = json.loads(result.stdout)
    assert (
        packet["info"]["spatial.digit-band"]["digits"]
        == format(value, "o")[::-1][start : start + count]
    )
    work = dict(
        packet["info"]["metrics"]["execution_metrics"]["construction"]["xor_rev8_work"]
    )
    assert work["contact_source_digits"] == 112
    assert work["contact_band_digits"] == count
    assert (
        not {"literal_steps", "literal_endpoints", "spatial_physical_rows"}
        & work.keys()
    )


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("pure", "native"))
def test_installed_adjacent_movers_refuse_or_take_exact_fallback(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    width, tick = 160, 32
    word = ["0"] * width
    word[0], word[5], word[9], word[35] = "1", "6", "6", "1"
    seed = int("".join(word), 8)
    command = (
        "xor3rev8",
        "--seed",
        str(seed),
        "--nth",
        str(tick),
        "--no-value",
        "--info",
        "spatial.digit-band",
        "--info",
        "metrics",
        "--spatial-band-start",
        "20",
        "--spatial-band-count",
        "8",
        "--format",
        "json",
    )
    python = installed_interpreter(mode)
    refusal = subprocess.run(
        console_command(python, *command, "--max-fallback-steps", "0"),
        env=installed_environment(),
        cwd=tmp_path,
        capture_output=True,
        text=True,
        timeout=10,
        check=False,
    )
    assert refusal.returncode == 2
    assert "max-fallback-steps" in refusal.stderr
    completed = subprocess.run(
        console_command(python, *command, "--max-fallback-steps", str(tick)),
        env=installed_environment(),
        cwd=tmp_path,
        capture_output=True,
        text=True,
        timeout=10,
        check=True,
    )
    value = seed
    for _ in range(tick):
        value = xor_oct_step(value, 3)
    packet = json.loads(completed.stdout)
    assert (
        packet["info"]["spatial.digit-band"]["digits"]
        == format(value, "o")[::-1][20:28]
    )
    work = dict(
        packet["info"]["metrics"]["execution_metrics"]["construction"]["xor_rev8_work"]
    )
    assert work["literal_steps"] == tick
    assert "contact_band_digits" not in work


def _installed_padded_band_work(
    mode: Literal["native", "pure"],
    tmp_path: Path,
    seed: int,
    ticks: int,
    literal_ticks: int,
) -> dict[str, int]:
    python = installed_interpreter(mode)
    value = seed
    for _ in range(literal_ticks):
        value = xor_oct_step(value, 2)
    env = installed_environment()
    env["NUMBER_COMPILER_ENABLE_XOR2_PADDED_PAIR"] = "1"
    command = console_command(
        python,
        "xor2rev8",
        "--seed",
        str(seed),
        "--nth",
        str(ticks),
        "--no-value",
        "--info",
        "spatial.digit-band",
        "--info",
        "metrics",
        "--spatial-band-start",
        "0",
        "--spatial-band-count",
        "32",
        "--max-fallback-steps",
        "0",
        "--format",
        "json",
    )
    result = subprocess.run(
        command,
        env=env,
        cwd=tmp_path,
        capture_output=True,
        text=True,
        check=True,
        timeout=10,
    )
    packet = json.loads(result.stdout)
    assert packet["info"]["spatial.digit-band"]["digits"] == format(value, "o")[
        ::-1
    ].ljust(32, "0")
    return dict(
        cast(
            "list[tuple[str, int]]",
            packet["info"]["metrics"]["execution_metrics"]["construction"][
                "xor_rev8_work"
            ],
        )
    )


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("pure", "native"))
def test_installed_xor_two_padded_pair(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    seed = int("41307" + "0" * 25, 8)
    ticks = 47
    work = _installed_padded_band_work(mode, tmp_path, seed, ticks, ticks)
    assert work["padded_pair_source_digits"] == 5
    assert work["padded_pair_band_digits"] == 32
    assert "literal_steps" not in work


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("multiplier", (2, 3))
@pytest.mark.parametrize("trailing_zeroes", (0, 2))
def test_installed_constant_run_preserves_both_edge_bands(
    mode: Literal["native", "pure"],
    multiplier: int,
    trailing_zeroes: int,
    tmp_path: Path,
) -> None:
    python = installed_interpreter(mode)
    seed = int("17" + "0" * 600 + "63" + "0" * trailing_zeroes, 8)
    value = seed
    ticks = 2
    for _ in range(ticks):
        value = xor_oct_step(value, multiplier)
    expected = format(value, "o")[::-1]
    env = installed_environment()
    env["NUMBER_COMPILER_ENABLE_XOR_REV8_SPATIAL"] = "1"
    for start in (0, len(expected) - 16):
        command = console_command(
            python,
            f"xor{multiplier}rev8",
            "--seed",
            str(seed),
            "--nth",
            str(ticks),
            "--no-value",
            "--info",
            "spatial.digit-band",
            "--info",
            "metrics",
            "--spatial-band-start",
            str(start),
            "--spatial-band-count",
            "16",
            "--format",
            "json",
        )
        result = subprocess.run(
            command,
            env=env,
            cwd=tmp_path,
            capture_output=True,
            text=True,
            timeout=10,
            check=True,
        )
        packet = json.loads(result.stdout)
        assert packet["value"] is None
        assert (
            packet["info"]["spatial.digit-band"]["digits"]
            == expected[start : start + 16]
        )
        work = dict(
            packet["info"]["metrics"]["execution_metrics"]["construction"][
                "xor_rev8_work"
            ]
        )
        assert work["spatial_constant_run_actions"] > 0
        assert work["spatial_constant_run_carry_evaluations"] <= (
            4 * multiplier * work["spatial_constant_run_actions"]
        )
        assert work["spatial_physical_rows"] == ticks
        assert "literal_steps" not in work


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("multiplier", (2, 3))
def test_installed_hermite_uses_physical_action(
    mode: Literal["native", "pure"], multiplier: int, tmp_path: Path
) -> None:
    seed = int("17" + "0" * 600 + "6300", 8)
    value = xor_oct_step(xor_oct_step(seed, multiplier), multiplier)
    digits = [(value >> (3 * i)) & 7 for i in range(256)]
    expected = [
        sum((-1) ** i * d for i, d in enumerate(digits)) % 16,
        sum(i * (-1) ** (i - 1) * d for i, d in enumerate(digits) if i) % 16,
    ]
    env = installed_environment()
    env["NUMBER_COMPILER_ENABLE_XOR_REV8_SPATIAL"] = "1"
    result = subprocess.run(
        console_command(
            installed_interpreter(mode),
            f"xor{multiplier}rev8",
            "--seed",
            str(seed),
            "--nth",
            "2",
            "--no-value",
            "--info",
            "spatial.hermite",
            "--info",
            "metrics",
            "--spatial-band-count",
            "256",
            "--format",
            "json",
        ),
        env=env,
        cwd=tmp_path,
        capture_output=True,
        text=True,
        timeout=10,
        check=True,
    )
    packet = json.loads(result.stdout)
    assert packet["info"]["spatial.hermite"]["coefficients"] == expected
    work = dict(
        packet["info"]["metrics"]["execution_metrics"]["construction"]["xor_rev8_work"]
    )
    assert work["spatial_hermite_powered_repeats"] > 0
    assert work["spatial_hermite_summary_nodes"] < len(digits)
    assert "literal_steps" not in work and "spatial_band_digits" not in work


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_hermite_trim_and_dense_refusal(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = installed_interpreter(mode)
    band_width = 16
    source_digits = "521" + "0" * 600
    shrinking_seed = int(source_digits, 8)
    trimmed = xor_oct_step(xor_oct_step(shrinking_seed, 2), 2)
    trimmed_digits = format(trimmed, "o")
    assert len(trimmed_digits) == len(source_digits) - 2
    last_physical = len(trimmed_digits) - 1
    env = installed_environment()
    env["NUMBER_COMPILER_ENABLE_XOR_REV8_SPATIAL"] = "1"
    band_flags = (
        "--no-value",
        "--spatial-band-count",
        str(band_width),
        "--format",
        "json",
        "--info",
    )
    source = subprocess.run(
        console_command(
            python,
            "xor2rev8",
            "--seed",
            str(shrinking_seed),
            "--nth",
            "2",
            "--spatial-band-start",
            str(last_physical),
            *band_flags,
            "spatial.hermite",
        ),
        env=env,
        cwd=tmp_path,
        capture_output=True,
        text=True,
        timeout=10,
        check=True,
    )
    packet = json.loads(source.stdout)
    assert packet["info"]["spatial.hermite"]["coefficients"] == [
        int(trimmed_digits[0]),
        0,
    ]

    # The dense shrink has no issued Hermite action, but the ordinary band
    # is still readable from the exact bounded evaluator.
    dense_seed, shrink_tick = 3, 1754
    dense = dense_seed
    for _ in range(shrink_tick):
        dense = xor_oct_step(dense, 3)
    dense_args = (
        "xor3rev8",
        "--seed",
        str(dense_seed),
        "--nth",
        str(shrink_tick),
        *band_flags,
    )
    exact = subprocess.run(
        console_command(python, *dense_args, "spatial.digit-band"),
        env=env,
        cwd=tmp_path,
        capture_output=True,
        text=True,
        timeout=10,
        check=True,
    )
    assert json.loads(exact.stdout)["info"]["spatial.digit-band"]["digits"] == "".join(
        str((dense >> (3 * i)) & 7) for i in range(band_width)
    )
    refused = subprocess.run(
        console_command(python, *dense_args, "spatial.hermite"),
        env=env,
        cwd=tmp_path,
        capture_output=True,
        text=True,
        timeout=10,
        check=False,
    )
    assert refused.returncode == 2
    assert "no source-issued spatial action" in refused.stderr


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("head", ("20", "521", "520"))
@pytest.mark.parametrize("astronomical", (False, True))
def test_installed_xor_two_normalized_padded_successor(
    mode: Literal["native", "pure"], head: str, astronomical: bool, tmp_path: Path
) -> None:
    seed = int(head + "0" * 24, 8)
    ticks = 10**100 if astronomical else 44
    # After the two-step entry, the three-phase pair rotor has six ticks.
    literal_ticks = 4 + (ticks - 4) % 6
    work = _installed_padded_band_work(mode, tmp_path, seed, ticks, literal_ticks)
    assert work["padded_entry_admissions"] == 1
    assert work["padded_entry_rotor_columns"] == len(head.rstrip("0")) + 1
    assert "literal_steps" not in work


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_cartier_jet_at_distinct_cuts(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    """Compare a signed readout with the independent installed digit route."""
    python = installed_interpreter(mode)
    for launch, start in ((console_command, 17), (module_command, 1042)):
        args = (
            "xor2rev8",
            "--seed",
            "3",
            "--nth-power10",
            "300",
            "--no-value",
            "--max-fallback-steps",
            "0",
            "--spatial-band-start",
            str(start),
            "--spatial-band-count",
            "4096",
            "--format",
            "json",
            "--info",
            "metrics",
            "--info",
        )
        band, jet = (
            json.loads(
                subprocess.run(
                    launch(python, *args, observation),
                    env=installed_environment(),
                    cwd=tmp_path,
                    capture_output=True,
                    text=True,
                    timeout=10,
                    check=True,
                ).stdout
            )["info"]
            for observation in ("spatial.digit-band", "spatial.hermite")
        )
        digits = band["spatial.digit-band"]["digits"]
        assert len(digits) == 4096
        # Evaluate the polynomial and its derivative at -1 by Horner's rule.
        value = derivative = 0
        for digit in reversed(digits):
            derivative, value = value - derivative, int(digit) - value
        assert jet["spatial.hermite"]["coefficients"] == [value % 16, derivative % 16]
        work = dict(
            jet["metrics"]["execution_metrics"]["construction"]["xor_rev8_work"]
        )
        assert work["cartier_hermite_calls"] == 1
        assert work["cartier_hermite_work"] > 0
        assert (
            not {"literal_steps", "cartier_band_digits", "cartier_endpoints"}
            & work.keys()
        )
