"""Exact finite root cuts use the fixed physical marker, not a backward stream."""

import json
from unittest.mock import patch

import pytest

from number_compiler.api.cli import main
from tests.support.assertions import assert_json_budget_refusal
from tests.support.radix_physical_cut import coprime_geometries, literal_sqrt2_cut


def _args(radicand: int, radix: int, multiplier: int, cut: int = 8) -> list[str]:
    return [
        "coprime-reverse-cut",
        "--seed",
        f"sqrt({radicand})",
        "--radix",
        str(radix),
        "--multiplier",
        str(multiplier),
        "--nth",
        "2",
        "--no-value",
        "--info",
        "arithmetic.continued-fraction",
        "--continued-fraction-physical-cut",
        str(cut),
        "--continued-fraction-source-digits",
        str(cut),
        "--continued-fraction-coefficients",
        "2",
        "--continued-fraction-max-work",
        "1000000000",
        "--format",
        "json",
    ]


@pytest.mark.parametrize(("radix", "multiplier"), coprime_geometries())
def test_root_cut_cli_matches_independent_fixed_width_literal(
    radix: int, multiplier: int, capsys: pytest.CaptureFixture[str]
) -> None:
    cut = 8
    value, first_width, expected = literal_sqrt2_cut(radix, multiplier, cut)
    from number_compiler.arithmetic.fields.quadratic_physical_cut import (
        QuadraticCutCFSource,
    )

    issued = QuadraticCutCFSource(2, radix, multiplier, cut, 4096, 1_000_000_000)
    assert issued.bracket(cut) == (value, value)
    assert issued.issued is not None and issued.issued.value == value
    assert main(_args(2, radix, multiplier), shared_cache=False) == 0
    info = json.loads(capsys.readouterr().out)["info"]["arithmetic.continued-fraction"]
    assert info["coefficients"] == expected
    assert info["topology"] == "finite_quadratic_radix_cut"
    assert (info["radix"], info["multiplier"]) == (radix, multiplier)
    assert info["source_width"] == 1 and info["first_width"] == first_width
    assert info["endpoint_side"] == "exact" and info["work_used"] > 0


def test_root_cut_preflights_and_refuses_ambiguous_markers(
    capsys: pytest.CaptureFixture[str],
) -> None:
    with patch(
        "number_compiler.arithmetic.fields.quadratic_physical_cut.certified_scaled_floor"
    ) as floor:
        for option in ("work", "state"):
            args = _args(2, 5, 2)
            if option == "work":
                args[args.index("--continued-fraction-max-work") + 1] = "1"
            else:
                args.extend(["--max-state-bits", "20"])
            assert main(args, shared_cache=False) == 2
            assert_json_budget_refusal(capsys)
        marked = _args(2, 10, 3)
        marked[marked.index("--seed") + 1] = "pi"
        marked[marked.index("--continued-fraction-max-work") + 1] = "0"
        marked.extend(["--continued-fraction-cut-mode", "marked"])
        assert main(marked, shared_cache=False) == 2
        assert_json_budget_refusal(capsys)
        for query in (_args(2, 5, 2), marked):
            query[query.index("--continued-fraction-coefficients") + 1] = "0"
            status = main(query, shared_cache=False)
            packet = json.loads(capsys.readouterr().out)
            info = packet["info"]["arithmetic.continued-fraction"]
            assert (status, info["work_used"], info["source_digits"]) == (0, 0, 0)
            assert info["first_width"] is None and info["source_width"] is None
        floor.assert_not_called()
    assert main(_args(2, 5, 2, 9), shared_cache=False) == 2
    assert "no integer marker" in capsys.readouterr().err
    assert main(_args(7, 5, 2, 3), shared_cache=False) == 2
    assert "no integer marker" in capsys.readouterr().err
    assert main(_args(4, 5, 2), shared_cache=False) == 2
    assert "square radicands" in capsys.readouterr().err


def test_registered_decimal_family_uses_the_same_explicit_cut(
    capsys: pytest.CaptureFixture[str],
) -> None:
    args = _args(2, 10, 3)
    args[0] = "2rev10"
    for flag in ("--radix", "--multiplier"):
        index = args.index(flag)
        del args[index : index + 2]
    assert main(args, shared_cache=False) == 0
    packet = json.loads(capsys.readouterr().out)
    assert packet["family"] == "2rev10"
    info = packet["info"]["arithmetic.continued-fraction"]
    assert info["radix"] == 10 and info["multiplier"] == 2
    assert info["topology"] == "finite_quadratic_radix_cut"


@pytest.mark.parametrize(
    ("seed", "radix", "multiplier", "kind", "offset"),
    [
        ("pi", 10, 3, "pi", 0),
        ("e", 10, 3, "e", 0),
        ("120+pi", 10, 3, "pi", 120),
        ("120+e", 10, 3, "e", 120),
        ("phi", 7, 3, "phi", 0),
        ("sqrt(1/2)", 5, 2, "half-root", 0),
        ("sqrt(4)", 5, 2, "integer-root", 0),
    ],
)
def test_marked_finite_real_cut_matches_enclosed_literal(
    seed: str,
    radix: int,
    multiplier: int,
    kind: str,
    offset: int,
    capsys: pytest.CaptureFixture[str],
) -> None:
    from tests.support.radix_physical_cut import enclosed_real_cut

    cut = 5
    source_width, first_width, coefficients = enclosed_real_cut(
        kind, radix, multiplier, cut, offset
    )
    assert len(coefficients) >= 2
    args = _args(2, radix, multiplier, cut)
    args[args.index("--seed") + 1] = seed
    args += ["--continued-fraction-cut-mode", "marked"]
    assert main(args, shared_cache=False) == 0
    info = json.loads(capsys.readouterr().out)["info"]["arithmetic.continued-fraction"]
    assert info["topology"] == "finite_real_radix_cut"
    assert info["coefficients"] == coefficients[:2]
    assert (info["source_width"], info["first_width"]) == (source_width, first_width)
    assert info["endpoint_side"] == "exact"
    if kind == "integer-root":
        assert first_width == 0


@pytest.mark.parametrize("ticks", (1, 3, 4))
def test_marked_zero_root_matches_finite_zero(
    ticks: int, capsys: pytest.CaptureFixture[str]
) -> None:
    for seed, mode in (("sqrt(0)", "marked"), ("0", "finite")):
        args = _args(0, 5, 2, 5)
        args[args.index("--seed") + 1] = seed
        args[args.index("--nth") + 1] = str(ticks)
        args[args.index("--continued-fraction-coefficients") + 1] = "1"
        args += ["--continued-fraction-cut-mode", mode]
        assert main(args, shared_cache=False) == 0
        packet = json.loads(capsys.readouterr().out)
        info = packet["info"]["arithmetic.continued-fraction"]
        assert packet["index"] == info["ticks"] == ticks
        assert info["coefficients"] == [0] and info["complete"]
        assert (info["source_width"], info["first_width"]) == (0, 0)
        assert info["endpoint_side"] == "exact" and info["work_used"] > 0


def test_zero_root_preserves_admission_and_budget_guards(
    capsys: pytest.CaptureFixture[str],
) -> None:
    legacy = _args(0, 5, 2, 5)
    assert main(legacy, shared_cache=False) == 2
    capsys.readouterr()
    negative = _args(-1, 5, 2, 5) + ["--continued-fraction-cut-mode", "marked"]
    assert main(negative, shared_cache=False) == 2
    capsys.readouterr()
    marked = _args(0, 5, 2, 5) + ["--continued-fraction-cut-mode", "marked"]
    marked[marked.index("--continued-fraction-max-work") + 1] = "0"
    assert main(marked, shared_cache=False) == 2
    assert_json_budget_refusal(capsys)
    marked[marked.index("--continued-fraction-coefficients") + 1] = "0"
    assert main(marked, shared_cache=False) == 0
    info = json.loads(capsys.readouterr().out)["info"]["arithmetic.continued-fraction"]
    assert info["work_used"] == info["source_digits"] == 0
    assert info["source_width"] is None and info["first_width"] is None
