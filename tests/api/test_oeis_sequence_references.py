"""Offline published controls for the reversal and decimal CF entry points."""

import json
import os
import subprocess
from collections.abc import Callable, Mapping
from fractions import Fraction
from itertools import pairwise
from pathlib import Path

import pytest

from devtools.checks.installed_environment import installed_environment
from number_compiler.api import (
    DoubleReverseTermQuery,
    FirstPalindromeQuery,
    FiveReverseTermQuery,
    NumberCompiler,
    ReverseAddTermQuery,
)
from number_compiler.api.cli import main
from tests.sequences.antihydra.support.mahler_harmonic_reference import mapping
from tests.sequences.antihydra.test_mahler_cf_cylinder import literal_forces
from tests.sequences.antihydra.test_mahler_continued_fraction import literal_matrix
from tests.support.installed_wheel_fixture import fixture_command
from tests.support.oeis import oeis_rows

_REVERSALS = (
    ("A036447", 2, DoubleReverseTermQuery),
    ("A045539", 5, FiveReverseTermQuery),
)
_POWER_ROWS = dict(oeis_rows("A000351"))
_PALINDROME_ROWS = oeis_rows("A065318")
_FIRST_HIT = 24
_CF_ARGS = (
    "antihydra",
    "--nth",
    "0",
    "--no-value",
    "--format",
    "json",
    "--info",
    "arithmetic.continued-fraction",
)


@pytest.mark.parametrize(("sequence", "multiplier", "query_type"), _REVERSALS)
def test_decimal_multiply_after_reverse_matches_shifted_oeis(
    sequence: str,
    multiplier: int,
    query_type: type[DoubleReverseTermQuery] | type[FiveReverseTermQuery],
) -> None:
    rows = oeis_rows(sequence)
    assert [n for n, _ in rows] == list(range(17))
    assert rows[0] == (0, 1)
    for (_, value), (_, following) in pairwise(rows):
        assert following == int(str(multiplier * value)[::-1])

    compiler = NumberCompiler()
    assert compiler.nth(query_type(0, seed=1)) == 1
    for n, value in rows:
        expected = multiplier * value
        term = compiler.project(query_type(n + 1, seed=1))
        digits = tuple(map(int, reversed(str(expected))))
        assert term.materialize() == expected
        assert term.source_digits() == digits
        assert term.digit(len(digits) - 1) == digits[-1]


def test_decimal_reverse_add_published_seeds_are_first_hits() -> None:
    assert [n for n, _ in _PALINDROME_ROWS] == list(range(1, 9))
    compiler = NumberCompiler()
    for _, seed in _PALINDROME_ROWS:
        value = seed
        for _ in range(_FIRST_HIT):
            word = str(value)
            assert word != word[::-1]
            value += int(word[::-1])
        assert str(value) == str(value)[::-1]

        source = ReverseAddTermQuery(0, seed=seed)
        assert compiler.first_palindrome(FirstPalindromeQuery(source, 23)) is None
        assert compiler.first_palindrome(FirstPalindromeQuery(source, 24)) == 24
        assert compiler.nth(ReverseAddTermQuery(24, seed=seed)) == value


def test_a006960_has_ordinary_decimal_ticks_from_seed_196() -> None:
    rows = oeis_rows("A006960")
    assert [n for n, _ in rows] == list(range(21))
    assert rows[0] == (0, 196)
    for (_, value), (_, following) in pairwise(rows):
        assert following == value + int(str(value)[::-1])


def test_a000351_pins_source_powers_by_exponent() -> None:
    assert tuple(_POWER_ROWS) == tuple(range(41))
    for exponent, value in _POWER_ROWS.items():
        assert value == 5**exponent
        assert Fraction(value, 10**exponent) == Fraction(1, 2**exponent)


@pytest.fixture(
    params=(
        "source",
        pytest.param("pure", marks=pytest.mark.validation),
        pytest.param("native", marks=pytest.mark.validation),
    )
)
def reference_cli(
    request: pytest.FixtureRequest,
    capsys: pytest.CaptureFixture[str],
    tmp_path: Path,
) -> Callable[..., tuple[int, str]]:
    if request.param == "source":

        def from_source(*args: str) -> tuple[int, str]:
            code = main(list(args))
            return code, capsys.readouterr().out

        return from_source

    setting = (
        "NUMBER_COMPILER_INSTALLED_PURE_PYTHON"
        if request.param == "pure"
        else "NUMBER_COMPILER_INSTALLED_PYTHON"
    )
    installed = os.environ.get(setting)
    if installed is None:
        pytest.skip(f"requires {request.param} wheel")
    interpreter = Path(installed)
    entry_point = interpreter.with_name("number-compiler")

    def from_wheel(*args: str) -> tuple[int, str]:
        result = subprocess.run(
            fixture_command(str(interpreter), entry_point, *args),
            env=installed_environment(),
            cwd=tmp_path,
            capture_output=True,
            text=True,
            check=False,
            timeout=15,
        )
        assert result.returncode in (0, 3), result.stderr
        return result.returncode, result.stdout

    return from_wheel


def test_reversal_cli_uses_physical_ticks_and_bounded_first_hit(
    reference_cli: Callable[..., tuple[int, str]],
) -> None:
    for sequence, multiplier, _ in _REVERSALS:
        family = f"{multiplier}rev10"
        rows = dict(oeis_rows(sequence))
        for tick, expected in ((0, 1), (5, multiplier * rows[4])):
            assert reference_cli(family, "--seed", "1", "--nth", str(tick)) == (
                0,
                f"{expected}\n",
            )
    seed = str(dict(_PALINDROME_ROWS)[1])
    for horizon, arrival in ((23, None), (25, 24)):
        code, output = reference_cli(
            "reverse-add",
            "--seed",
            seed,
            "--first-palindrome-within",
            str(horizon),
            "--format",
            "json",
        )
        assert code == 0
        info = mapping(mapping(json.loads(output))["info"])
        assert info["first-palindrome-within"] == {
            "first_generation": arrival,
            "searched_through": horizon if arrival is None else arrival,
        }


def test_cf_moving_band_matches_direct_and_reciprocal_windows(
    reference_cli: Callable[..., tuple[int, str]],
) -> None:
    exponent, cut, width, rows = 12, 7, 4, 5
    direct: list[str] = []
    reciprocal: list[str] = []
    for offset in range(rows):
        n = exponent + offset
        whole = str(_POWER_ROWS[n])
        direct.append(whole[-(cut + offset) :][:width])
        fraction_digits = whole.zfill(n)
        left = exponent - cut
        reciprocal.append(fraction_digits[left : left + width])
    assert direct == reciprocal == ["4140", "2070", "1035", "0517", "5258"]

    code, output = reference_cli(
        *_CF_ARGS, "--continued-fraction-band", f"{exponent},{cut},{width},{rows}"
    )
    assert code == 0
    result = _cf_view(output)
    assert result["status"] == "available"
    assert result["coefficient_count"] == rows * width
    assert result["matrix"] == _json_matrix("".join(reciprocal))

    # A wider cut leaves the significant digits on a later row.
    assert len(str(_POWER_ROWS[14])) < 9 + 2
    assert str(_POWER_ROWS[14]).zfill(14)[3:7] == "0610"
    code, output = reference_cli(*_CF_ARGS, "--continued-fraction-band", "12,9,4,5")
    assert code == 3
    assert _cf_view(output)["status"] == "unavailable"


@pytest.mark.parametrize("modulus", (5, 25))
def test_cf_fixed_cut_consumer_keeps_zero_filled_residue_rows(
    reference_cli: Callable[..., tuple[int, str]], modulus: int
) -> None:
    exponent, cut, width, rows = 12, 7, 4, 5
    windows = [
        str(_POWER_ROWS[n])[-cut:].zfill(cut)[:width]
        for n in range(exponent, exponent + rows)
    ]
    assert windows[1] == "0703"
    code, output = reference_cli(
        *_CF_ARGS,
        "--continued-fraction-temporal-band",
        f"{exponent},{cut},{width},{rows}",
        "--modulus",
        str(modulus),
    )
    assert code == 0
    result = _cf_view(output)
    assert result["status"] == "available"
    assert result["matrix"] == [
        [entry % modulus for entry in row] for row in _json_matrix("".join(windows))
    ]


@pytest.mark.parametrize("horizon", (31, 72))
def test_cf_cylinder_matches_first_decisive_prefix_of_significant_digits(
    reference_cli: Callable[..., tuple[int, str]], horizon: int
) -> None:
    digits = [
        int(digit)
        for exponent, value in _POWER_ROWS.items()
        if exponent > 0
        for digit in str(value)
    ]
    for count in range(1, len(digits) + 1):
        expected = literal_matrix(digits[:count])
        if literal_forces(expected, horizon):
            break
    else:
        pytest.fail("A000351 extract exhausted before the first decisive cut")

    args = (*_CF_ARGS, "--safety-horizon", str(horizon))
    code, output = reference_cli(
        *args, "--continued-fraction-max-coefficients", str(count - 1)
    )
    assert code == 3
    result = _cf_view(output)
    assert result["status"] == "unknown"
    assert result["coefficient_count"] == count - 1

    code, output = reference_cli(*args, "--continued-fraction-max-coefficients", "100")
    assert code == 0
    result = _cf_view(output)
    assert result["status"] == "available"
    assert result["coefficient_count"] == count
    assert result["matrix"] == [list(row) for row in expected]
    (q, prev_q), (p, prev_p) = expected
    low, high = sorted((Fraction(p, q), Fraction(p + prev_p, q + prev_q)))
    for key, endpoint in (("fraction_lower", low), ("fraction_upper", high)):
        assert result[key] == {
            "numerator": endpoint.numerator,
            "denominator": endpoint.denominator,
        }


def _cf_view(output: str) -> Mapping[object, object]:
    info = mapping(mapping(json.loads(output))["info"])
    return mapping(info["arithmetic.continued-fraction"])


def _json_matrix(word: str) -> list[list[int]]:
    return [list(row) for row in literal_matrix(list(map(int, word)))]
