"""Installed XOR real windows preserve signed spatial coordinates."""

import json
from functools import partial
from pathlib import Path
from typing import Literal

import pytest

from tests.support.installed_wheel_fixture import (
    find_installed_interpreter,
    run_installed_console,
)

pytestmark = pytest.mark.validation


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_xor_spatial_windows(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    python = find_installed_interpreter(mode)
    if python is None:
        pytest.skip("set the appropriate installed wheel interpreter")
    cli = partial(run_installed_console, python, tmp_path)

    for family in ("xor2rev8", "xor3rev8"):
        for seed in ("1/7", "sqrt(2)", "120+pi"):
            base = (family, "--seed", seed, "--nth", "2", "--format", "json")
            spatial = ("--spatial-band-start", "-1", "--spatial-band-count", "5")
            canonical = json.loads(cli(*base, *spatial).stdout)["info"][
                "spatial.digit-band"
            ]
            from tests.api.test_xor_fixed_marker_band import finite_sheet_reference
            from tests.api.test_xor_real import octal_window_reference_source

            source = octal_window_reference_source(seed)
            expected = finite_sheet_reference(source, int(family[3]), -3, 5)
            assert canonical["start"] == -1
            assert canonical["coordinate"] == "radix_relative_left_to_right"
            assert canonical["digits"] == list(reversed(expected))
            cli(*base, "--xor-real-band-start", "-3", expected=2)


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_certified_real_windows(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    from tests.api.test_certified_band_cli import (
        DOMAINS,
        SEEDS,
        marked_window,
        window_args,
    )
    from tests.support.installed_wheel_fixture import installed_interpreter
    from tests.validation.reversal.test_installed_pi_radix import measured_window

    python = installed_interpreter(mode)
    for family, radix, multiplier in DOMAINS:
        for seed in (*SEEDS, "sqrt(2)"):
            args = window_args(family, seed)
            result = (
                run_installed_console(python, tmp_path, *args, timeout=10)
                if radix == 8
                else measured_window(python, tmp_path, mode, *args, pi_source=False)
            )
            packet = json.loads(result.stdout)
            assert packet["family"] == family and packet["output_base"] == radix
            assert packet["info"]["spatial.digit-band"] == {
                "coordinate": "radix_relative_left_to_right",
                "start": -7,
                "digits": marked_window(seed, radix, multiplier),
            }


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_rational_and_perfect_root_bands(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    from fractions import Fraction

    from tests.api.test_certified_band_cli import DOMAINS
    from tests.support.installed_wheel_fixture import installed_interpreter

    cli = partial(run_installed_console, installed_interpreter(mode), tmp_path)
    for family, radix, _ in DOMAINS:
        if radix == 8:
            continue  # Covered above by the fixed-marker sheet reference.
        for fraction, root in (("1/7", "sqrt(1/49)"), ("1/2", "root(3,1/8)")):
            args = (family, "--nth", "2", "--format", "json", "--seed")
            endpoint = Fraction(json.loads(cli(*args, fraction).stdout)["value"])
            expected = [
                int(endpoint * Fraction(radix) ** i) % radix for i in range(-2, 6)
            ]
            for source in (fraction, root):
                result = json.loads(
                    cli(
                        *args,
                        source,
                        "--spatial-band-start",
                        "-2",
                        "--spatial-band-count",
                        "8",
                    ).stdout
                )
                assert result["value"] is None
                assert result["output_base"] == radix
                assert result["info"]["spatial.digit-band"] == {
                    "coordinate": "radix_relative_left_to_right",
                    "start": -2,
                    "digits": expected,
                }


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_reverse_add_marked_endpoints(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    from tests.support.installed_wheel_fixture import installed_interpreter

    cli = partial(
        run_installed_console, installed_interpreter(mode), tmp_path, "reverse-add"
    )
    band = ("--spatial-band-start", "-1", "--spatial-band-count", "6")
    for seed, tick, radix, digits in (
        ("8/7", 2, 10, [1, 3, 4, 5, 0, 5]),
        ("8/7", 2, 8, [0, 4, 4, 4, 4, 4]),
        ("root(3,1/8)", 1, 8, [0, 1, 0, 0, 0, 0]),
        ("sqrt(9801)", 1, 10, [9, 8, 0, 0, 0, 0]),
    ):
        packet = json.loads(
            cli(
                "--seed",
                seed,
                "--nth",
                str(tick),
                "--base",
                str(radix),
                *band,
                "--format",
                "json",
            ).stdout
        )
        assert packet["value"] is None and packet["output_base"] == radix
        assert packet["info"]["spatial.digit-band"] == {
            "coordinate": "radix_relative_left_to_right",
            "start": -1,
            "digits": digits,
        }
    refusal = cli("--seed", "196", "--nth", "2", *band, expected=2)
    assert "require an exact rational or perfect root" in refusal.stderr
