"""Compare exact marked real observations with independent rational brackets."""

import json
from fractions import Fraction
from math import factorial, isqrt

import pytest

from number_compiler.api.cli import main
from tests.api.test_xor_fixed_marker_band import finite_sheet_reference
from tests.api.test_xor_real import enclosed_radix_reference

DOMAINS = (
    ("2rev10", 10, 2),
    ("5rev10", 10, 5),
    ("2rev6", 6, 2),
    ("3rev6", 6, 3),
    ("2rev14", 14, 2),
    ("xor2rev8", 8, 2),
    ("xor3rev8", 8, 3),
)
SEEDS = ("phi", "(1+sqrt(5))/2", "e", "120+e")


def marked_window(seed: str, radix: int, multiplier: int) -> list[int]:
    """Bracket the first pair's source independently of CLI precision selection."""
    if seed == "sqrt(2)":
        scale = 8**150
        low = Fraction(isqrt(2 * scale**2), scale)
        high = low + Fraction(1, scale)
    elif seed in ("phi", "(1+sqrt(5))/2"):
        scale = 8**150
        root = isqrt(5 * scale**2)
        low = Fraction(scale + root, 2 * scale)
        high = low + Fraction(1, 2 * scale)
    else:
        low = sum(
            (Fraction(1, factorial(k)) for k in range(101)),
            Fraction(120 if seed == "120+e" else 0),
        )
        high = low + Fraction(2, factorial(101))
    if radix == 8:
        assert int(low * 8**128) == int(high * 8**128)
        return list(reversed(finite_sheet_reference(low, multiplier, -12, 20)))
    return enclosed_radix_reference(radix, multiplier, -7, 20, low, high)


def window_args(family: str, seed: str) -> list[str]:
    return [
        family,
        "--seed",
        seed,
        "--nth",
        "2",
        "--spatial-band-start",
        "-7",
        "--spatial-band-count",
        "20",
        "--format",
        "json",
    ]


@pytest.mark.parametrize(("family", "radix", "multiplier"), DOMAINS)
@pytest.mark.parametrize("seed", SEEDS)
def test_certified_real_window(
    family: str,
    radix: int,
    multiplier: int,
    seed: str,
    capsys: pytest.CaptureFixture[str],
) -> None:
    assert main(window_args(family, seed), shared_cache=False) == 0
    packet = json.loads(capsys.readouterr().out)
    assert packet["family"] == family and packet["output_base"] == radix
    assert packet["info"]["spatial.digit-band"] == {
        "coordinate": "radix_relative_left_to_right",
        "start": -7,
        "digits": marked_window(seed, radix, multiplier),
    }


@pytest.mark.parametrize("family", ["xor3rev8", "2rev14"])
@pytest.mark.parametrize("seed", ["phi", "120+e"])
def test_real_window_limits(
    family: str, seed: str, capsys: pytest.CaptureFixture[str]
) -> None:
    assert (
        main([*window_args(family, seed), "--max-state-bits", "16"], shared_cache=False)
        == 2
    )
    assert json.loads(capsys.readouterr().out)["status"] == "budget_exhausted"
