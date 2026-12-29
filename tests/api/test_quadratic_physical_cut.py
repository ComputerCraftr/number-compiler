"""Exact finite root cuts use the fixed physical marker, not a backward stream."""

import json
from unittest.mock import patch

import pytest

from number_compiler.api.cli import main
from tests.support.assertions import assert_json_budget_refusal
from tests.support.radix_physical_cut import coprime_geometries, literal_sqrt2_cut


def _args(
    radicand: int, radix: int, multiplier: int, cut: int = 8, *, coefficients: int = 2
) -> list[str]:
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
        str(coefficients),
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
    observed: list[tuple[list[int], bool, int, int, str]] = []
    for seed, mode in (("sqrt(0)", "marked"), ("0", "finite")):
        args = _args(0, 5, 2, 5, coefficients=1)
        args[args.index("--seed") + 1] = seed
        args[args.index("--nth") + 1] = str(ticks)
        args += ["--continued-fraction-cut-mode", mode]
        assert main(args, shared_cache=False) == 0
        packet = json.loads(capsys.readouterr().out)
        info = packet["info"]["arithmetic.continued-fraction"]
        assert packet["index"] == info["ticks"] == ticks
        assert info["work_used"] > 0
        observed.append(
            (
                info["coefficients"],
                info["complete"],
                info["source_width"],
                info["first_width"],
                info["endpoint_side"],
            )
        )
    assert observed == [([0], True, 0, 0, "exact")] * 2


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
    empty = _args(0, 5, 2, 5, coefficients=0) + [
        "--continued-fraction-cut-mode",
        "marked",
    ]
    empty[empty.index("--continued-fraction-max-work") + 1] = "0"
    assert main(empty, shared_cache=False) == 0
    info = json.loads(capsys.readouterr().out)["info"]["arithmetic.continued-fraction"]
    assert info["work_used"] == info["source_digits"] == 0
    assert info["source_width"] is None and info["first_width"] is None


@pytest.mark.parametrize(
    ("degree", "radicand", "floor"),
    [(1, "13/10", 130), (3, "2", 125), (3, "1/8", 50), (5, "0", 0), (64, "2", 101)],
)
def test_marked_root_uses_certified_cell_and_exact_degree(
    degree: int, radicand: str, floor: int, capsys: pytest.CaptureFixture[str]
) -> None:
    from fractions import Fraction

    from tests.support.radix_physical_cut import literal_rational_cut

    value = Fraction(radicand)
    assert floor**degree <= value * 100**degree < (floor + 1) ** degree
    width, first, coefficients = literal_rational_cut(Fraction(floor, 100), 10, 3, 2)
    args = _args(2, 10, 3, 2) + ["--continued-fraction-cut-mode", "marked"]
    args[args.index("--seed") + 1] = f"root({degree},{radicand})"
    args[args.index("--continued-fraction-coefficients") + 1] = str(len(coefficients))
    args[args.index("--continued-fraction-max-work") + 1] = str(10**15)
    assert main(args, shared_cache=False) == 0
    info = json.loads(capsys.readouterr().out)["info"]["arithmetic.continued-fraction"]
    assert info["source"] == {
        "degree": degree,
        "numerator": value.numerator,
        "denominator": value.denominator,
    }
    assert info["coefficients"] == coefficients and info["complete"]
    assert (info["source_width"], info["first_width"]) == (width, first)
    assert info["topology"] == "finite_real_radix_cut"


def test_marked_root_refuses_before_scaled_power_or_root(
    capsys: pytest.CaptureFixture[str],
) -> None:
    owner = "number_compiler.arithmetic.fields.quadratic_physical_cut"
    args = _args(2, 10, 3, 12)
    args[args.index("--seed") + 1] = "root(3,2)"
    marked = args + ["--continued-fraction-cut-mode", "marked"]
    with (
        patch(f"{owner}.radix_scale") as scale,
        patch(f"{owner}.integer_root") as root,
        patch(f"{owner}.scale_product") as product,
    ):
        for flags in ([], ["--continued-fraction-cut-mode", "phase"]):
            assert main(args + flags, shared_cache=False) == 2
            assert capsys.readouterr().err
        for flag, value in (
            ("--max-state-bits", "64"),
            ("--continued-fraction-max-source-digits", "11"),
        ):
            assert main(marked + [flag, value], shared_cache=False) == 2
            assert_json_budget_refusal(capsys)
        marked[marked.index("--continued-fraction-max-work") + 1] = "1"
        assert main(marked, shared_cache=False) == 2
        assert_json_budget_refusal(capsys)
        scale.assert_not_called()
        root.assert_not_called()
        product.assert_not_called()


def test_marked_root_grid_transition_each_degree() -> None:
    from fractions import Fraction

    from number_compiler.arithmetic.fields.quadratic_physical_cut import (
        QuadraticCutCFSource,
    )
    from tests.support.radix_physical_cut import literal_physical_cut

    for degree in range(1, 65):
        for delta in (-1, 0, 1):
            seed = Fraction(2 * 17**degree + delta, 2 * 100**degree)
            expected = literal_physical_cut(
                Fraction(16 if delta < 0 else 17, 100), 10, 3, 2
            )
            issued = QuadraticCutCFSource(
                seed, 10, 3, 2, 2048, 10**15, ticks=1, degree=degree
            )
            assert issued.bracket(2) == (expected, expected)
