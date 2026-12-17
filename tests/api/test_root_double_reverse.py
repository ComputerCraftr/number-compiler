"""General exact roots retain rational and carry boundaries."""

import json
from fractions import Fraction

import pytest

from number_compiler import NumberCompiler
from number_compiler.api.cli import main
from number_compiler.resources.budget_exhausted import BudgetExhausted


def test_exact_root_sources() -> None:
    compiler = NumberCompiler(shared_cache=False)
    assert compiler.root_double_reverse_band(Fraction(2), 3, 0, 0, 12) == tuple(
        map(int, "125992104989")
    )
    assert compiler.nth_root_double_reverse(Fraction(1, 8), 3, 2) == Fraction(1, 5)
    assert compiler.nth_root_double_reverse(
        Fraction(8), 3, 2
    ) == compiler.nth_rational_double_reverse(Fraction(2), 2)
    with pytest.raises(ValueError):
        compiler.root_double_reverse_band(Fraction(2), 0, 0, 0, 1)
    with pytest.raises(ValueError):
        compiler.root_double_reverse_band(Fraction(2), 3, 1, 0, 1)
    with pytest.raises(BudgetExhausted):
        compiler.root_double_reverse_band(Fraction(2), 3, 0, 0, 12, max_state_bits=8)


def test_root_cli(capsys: pytest.CaptureFixture[str]) -> None:
    assert main(["2rev10", "--seed", "root(3,1/8)", "--nth", "2"]) == 0
    assert capsys.readouterr().out.strip() == "1/5"
    argv = [
        "2rev10",
        "--seed",
        "root(3,2)",
        "--nth",
        "0",
        "--format",
        "json",
        "--info",
        "spatial.digit-band",
        "--spatial-band-start",
        "0",
        "--spatial-band-count",
        "12",
    ]
    assert main(argv) == 0
    assert json.loads(capsys.readouterr().out)["info"]["spatial.digit-band"][
        "digits"
    ] == list(map(int, "125992104989"))
    with pytest.raises(SystemExit):
        main(["2rev10", "--seed", "root(0,2)", "--nth", "0"])


def test_scaled_root_certificate_and_admission() -> None:
    compiler = NumberCompiler(shared_cache=False)
    for degree in (2, 3, 5, 64):
        source = Fraction(1, 7)
        digits = compiler.root_double_reverse_band(source, degree, 0, 1, 12)
        value = int("".join(map(str, digits)))
        assert value**degree * 7 <= 10 ** (12 * degree) < (value + 1) ** degree * 7
    for seed in (Fraction(-1), Fraction(-1, 8)):
        with pytest.raises(ValueError):
            compiler.nth_root_double_reverse(seed, 3, 2)
    with pytest.raises(BudgetExhausted):
        compiler.root_double_reverse_band(Fraction(2), 3, 0, 10**20, 1)
    assert compiler.nth_root_double_reverse(Fraction(0), 3, 2) == 0
