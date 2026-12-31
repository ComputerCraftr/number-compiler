"""Invalid marked clocks are rejected before source or band work."""

from contextlib import redirect_stderr, redirect_stdout
from fractions import Fraction
from io import StringIO
from unittest.mock import patch

import pytest

from number_compiler import NumberCompiler
from number_compiler.api import cli_requests
from number_compiler.api.cli import main
from number_compiler.arithmetic.contracts.family_identity import FamilyId

_ORDINARY = ("2rev10", "5rev10", "2rev6", "3rev6", "2rev14")
_XOR = ("xor2rev8", "xor3rev8")


def _run(args: list[str]) -> tuple[int, str]:
    stdout, stderr = StringIO(), StringIO()
    with redirect_stdout(stdout), redirect_stderr(stderr):
        try:
            status = main(args, shared_cache=False)
        except SystemExit as exc:
            assert exc.code == 2
            status = 2
    return status, stdout.getvalue() + stderr.getvalue()


@pytest.mark.parametrize("family", _ORDINARY + _XOR)
@pytest.mark.parametrize("seed", ("sqrt(2/3)", "1/2", "120+pi"))
@pytest.mark.parametrize(
    "band", ([], ["--spatial-band-start", "0", "--spatial-band-count", "1"])
)
def test_invalid_source_clock_precedes_band_root_and_compiler(
    family: str, seed: str, band: list[str]
) -> None:
    with (
        patch.object(
            cli_requests, "bounded_index", wraps=cli_requests.bounded_index
        ) as parse,
        patch.object(
            cli_requests, "marked_band", side_effect=AssertionError("band work")
        ),
        patch(
            "number_compiler.sequences.double_reverse.radix_window.exact_root",
            side_effect=AssertionError("root work"),
        ),
        patch(
            "number_compiler.api.number_api.NumberCompiler",
            side_effect=AssertionError("compiler work"),
        ),
    ):
        status, output = _run([family, "--seed", seed, "--nth", "1", *band])
    assert status == 2
    assert (
        "even physical tick" in output
        if family in _ORDINARY
        else "exactly two ticks" in output
    )
    assert parse.call_count == 1


@pytest.mark.parametrize("family", _ORDINARY + _XOR)
def test_integer_roots_and_reduced_integer_fractions_keep_odd_ticks(
    family: str,
) -> None:
    for seed in ("sqrt(4)", "4/2"):
        assert _run([family, "--seed", seed, "--nth", "1"])[0] == 0


@pytest.mark.parametrize("family", _XOR)
def test_xor_finite_cut_still_requires_exactly_two_ticks(family: str) -> None:
    status, output = _run(
        [family, "--seed", "1/7", "--nth", "1", "--xor-cut-places", "3"]
    )
    assert status == 2 and "exactly two ticks" in output


def test_index_errors_precede_source_and_band_work() -> None:
    with (
        patch(
            "number_compiler.sequences.double_reverse.radix_window.exact_root",
            side_effect=AssertionError("root work"),
        ),
        patch.object(
            cli_requests, "marked_band", side_effect=AssertionError("band work")
        ),
    ):
        status, output = _run(
            ["2rev10", "--seed", "sqrt(2/3)", "--nth", "9", "--max-index-bits", "2"]
        )
        assert status != 0 and "max-index-bits" in output
        with pytest.raises(SystemExit):
            cli_requests.parse_request(["2rev10", "--seed", "sqrt(2/3)", "--nth", "1x"])


@pytest.mark.parametrize("family", _ORDINARY)
def test_direct_band_admission_precedes_invalid_window(family: str) -> None:
    compiler = NumberCompiler(shared_cache=False)
    domain = FamilyId(family)
    with pytest.raises(ValueError, match="even physical tick"):
        compiler.rational_reverse_band(Fraction(1, 2), 1, 0, 0, domain)
    with pytest.raises(ValueError, match="even physical tick"):
        compiler.root_reverse_band(Fraction(2, 3), 2, 1, 0, 0, domain)


def test_reverse_add_keeps_odd_rational_and_perfect_root() -> None:
    for seed in ("1/2", "root(3,1/8)"):
        assert (
            _run(["reverse-add", "--seed", seed, "--nth", "1", "--base", "12"])[0] == 0
        )


@pytest.mark.parametrize(
    ("seed", "base", "tick", "extra"),
    [
        ("sqrt(2)", "2", "4", []),
        ("phi", "2", "-1", []),
        ("phi", "2", "bad", []),
        ("phi", "3", "1", []),
        ("pi", "2", "1", []),
        ("e", "2", "1", []),
        ("sqrt(4)", "2", "1", []),
        ("1/2", "2", "1", []),
        ("sqrt(2)", "2", "2", ["--max-steps", "1"]),
        ("phi", "2", "1", ["--max-state-bits", "2"]),
        ("phi", "2", "1", ["--max-radix-work", "1"]),
        ("3/2", "2", "1", ["--max-output-bits", "1"]),
        ("phi", "2", "1", ["--info", "metrics"]),
        ("phi", "2", "1", ["--backward-source", "complement_reflected"]),
    ],
)
def test_backward_guard_precedes_readout(
    seed: str, base: str, tick: str, extra: list[str]
) -> None:
    with (
        patch(
            "number_compiler.api.cli.execute_marked_reverse",
            side_effect=AssertionError("execution"),
        ),
        patch(
            "number_compiler.arithmetic.fields.certified_real._read_binary_band",
            side_effect=AssertionError("readout"),
        ),
    ):
        status, _ = _run(
            [
                "reverse-add",
                "--seed",
                seed,
                "--base",
                base,
                "--nth",
                tick,
                "--backward-source",
                "zero_padded",
                *extra,
            ]
        )
    assert status == 2


def test_inverse_residue_preserves_preperiod_and_refuses_finite_source() -> None:
    for seed in ("1/13", "1/26"):
        args = ["reverse-add", "--seed", seed, "--base", "10", "--nth", "1"]
        expected = _run(args)
        assert expected[0] == 0
        assert _run([*args, "--backward-source", "inverse_residue"]) == expected
    for family, seed in (
        ("reverse-add", "3/2"),
        ("2rev10", "1/13"),
        ("xor2rev8", "1/13"),
    ):
        assert (
            _run(
                [
                    family,
                    "--seed",
                    seed,
                    "--nth",
                    "2",
                    "--backward-source",
                    "inverse_residue",
                ]
            )[0]
            == 2
        )
    assert _run(["reverse-add", "--seed", "3/2", "--base", "2", "--nth", "1"]) == (
        0,
        "3\n",
    )


def test_help_describes_both_marked_tick_ranges() -> None:
    stdout = StringIO()
    with redirect_stdout(stdout), pytest.raises(SystemExit) as exit_info:
        main(["reverse-add", "--help"], shared_cache=False)
    assert exit_info.value.code == 0
    help_text = " ".join(stdout.getvalue().split())
    assert "complement_reflected ticks 0..2" in help_text
    assert "zero_padded ticks 0..3" in help_text


def test_reverse_add_clock_precedes_rational_source_work() -> None:
    args = ["reverse-add", "--seed", "sqrt(1/36)", "--nth", "1", "--base", "8"]
    with patch.object(
        cli_requests,
        "normalize_reverse_add_source",
        side_effect=AssertionError("unfunded rational source normalization"),
    ):
        for mode in ([], ["--backward-source", "inverse_residue"]):
            status, output = _run([*args, *mode, "--max-steps", "0"])
            assert status == 2 and "--max-steps" in output
    for base in ("8", "10"):
        # 1/6 has a transient and a nonzero repeating tail in both bases.
        funded = [*args[:-1], base, "--max-steps", "1"]
        expected = _run([*funded, "--backward-source", "inverse_residue"])
        assert expected[0] == 0
        with patch.object(
            cli_requests, "bounded_index", wraps=cli_requests.bounded_index
        ) as parse:
            assert _run(funded) == expected
            assert parse.call_count == 1
