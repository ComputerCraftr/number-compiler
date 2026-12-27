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


def test_sqrt_cli_reduces_perfect_square_and_forwards_cache_isolation(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    assert main(["2rev10", "--seed", "sqrt(1/4)", "--nth", "2"]) == 0
    assert capsys.readouterr().out.strip() == "1/5"

    def forbid_band(*_args: object, **_kwargs: object) -> tuple[int, ...]:
        raise AssertionError("output-bit refusal should precede root evaluation")

    monkeypatch.setattr(NumberCompiler, "root_double_reverse_band", forbid_band)
    assert (
        main(
            [
                "2rev10",
                "--seed",
                "sqrt(2)",
                "--nth",
                "2",
                "--format",
                "json",
                "--info",
                "spatial.digit-band",
                "--spatial-band-count",
                "16",
                "--max-output-bits",
                "63",
            ],
            shared_cache=False,
        )
        == 2
    )
    assert json.loads(capsys.readouterr().out)["status"] == "budget_exhausted"

    observed: list[tuple[int, bool]] = []
    original_init = NumberCompiler.__init__

    def record_init(
        self: NumberCompiler,
        *,
        max_cached_terms: int = 8,
        max_context_nodes: int | None = None,
        max_cache_entries: int | None = None,
        shared_cache: bool = True,
    ) -> None:
        observed.append((max_cached_terms, shared_cache))
        original_init(
            self,
            max_cached_terms=max_cached_terms,
            max_context_nodes=max_context_nodes,
            max_cache_entries=max_cache_entries,
            shared_cache=shared_cache,
        )

    def fake_band(*_args: object, **_kwargs: object) -> tuple[int, ...]:
        return (1, 4)

    monkeypatch.setattr(NumberCompiler, "__init__", record_init)
    monkeypatch.setattr(NumberCompiler, "root_double_reverse_band", fake_band)
    assert (
        main(
            [
                "2rev10",
                "--seed",
                "sqrt(2)",
                "--nth",
                "0",
                "--format",
                "json",
                "--info",
                "spatial.digit-band",
                "--spatial-band-count",
                "2",
            ],
            shared_cache=False,
        )
        == 0
    )
    assert observed == [(0, False)]


def test_root_band_index_budget_source_work_and_integer_dispatch(
    capsys: pytest.CaptureFixture[str],
) -> None:
    for start in ("100", "-100"):
        assert (
            main(
                [
                    "2rev10",
                    "--seed",
                    "sqrt(2)",
                    "--nth",
                    "0",
                    "--format",
                    "json",
                    "--info",
                    "spatial.digit-band",
                    "--spatial-band-start",
                    start,
                    "--spatial-band-count",
                    "1",
                    "--max-index-bits",
                    "1",
                ]
            )
            == 2
        )
        assert json.loads(capsys.readouterr().out)["status"] == "budget_exhausted"

    compiler = NumberCompiler(shared_cache=False)
    with pytest.raises(BudgetExhausted, match="work limit"):
        compiler.sqrt_double_reverse_band(Fraction(2), 0, 100, 1, max_work=1)
    with pytest.raises(BudgetExhausted, match="work limit"):
        compiler.sqrt_double_reverse_band(Fraction(2), 0, 100, 1, max_work=100)
    assert compiler.sqrt_double_reverse_band(Fraction(2), 0, 100, 1) == (7,)

    for seed in ("2", "2.0", "2/1", "sqrt(4)", "root(1,2)", "root(3,8)"):
        assert main(["2rev10", "--seed", seed, "--nth", "1"]) == 0
        assert capsys.readouterr().out.strip() == "4"


@pytest.mark.parametrize("value", [-1, -8, True, 1.5])
def test_integer_root_rejects_invalid_radicands(value: object) -> None:
    from typing import cast

    from number_compiler.sequences.double_reverse.radix_window import integer_root

    with pytest.raises((TypeError, ValueError)):
        integer_root(cast(int, value), 3)


@pytest.mark.parametrize("seed", ["-1", "-1/2", "sqrt(-2)", "root(3,-2)"])
def test_cli_rejects_negative_seeds(
    seed: str, capsys: pytest.CaptureFixture[str]
) -> None:
    assert main(["2rev10", "--seed", seed, "--nth", "0"]) == 2
    capsys.readouterr()


@pytest.mark.parametrize(
    "seed", ["root(0,2)", "root(65,2)", "root(3,)", "sqrt(2/0)", "1/0", "1.2.3"]
)
def test_cli_rejects_invalid_seed_syntax(seed: str) -> None:
    with pytest.raises(SystemExit):
        main(["2rev10", "--seed", seed, "--nth", "0"])


@pytest.mark.parametrize("value", [-1, True, 1.5])
def test_api_rejects_invalid_ticks_and_counts(value: object) -> None:
    from typing import cast

    compiler = NumberCompiler(shared_cache=False)
    invalid = cast(int, value)
    with pytest.raises((TypeError, ValueError)):
        compiler.nth_rational_double_reverse(Fraction(1, 7), invalid)
    with pytest.raises((TypeError, ValueError)):
        compiler.root_double_reverse_band(Fraction(2), 3, invalid, 0, 1)
    with pytest.raises((TypeError, ValueError)):
        compiler.sqrt_double_reverse_band(Fraction(2), 0, 0, invalid)


@pytest.mark.parametrize("value", [True, 1.5])
def test_root_band_rejects_noninteger_start(value: object) -> None:
    from typing import cast

    with pytest.raises((TypeError, ValueError)):
        NumberCompiler(shared_cache=False).root_double_reverse_band(
            Fraction(2), 3, 0, cast(int, value), 1
        )


@pytest.mark.parametrize("seed", [Fraction(-1, 7), -1, True, 0.5])
def test_api_rejects_invalid_fraction_and_root_seeds(seed: object) -> None:
    from typing import cast

    compiler = NumberCompiler(shared_cache=False)
    source = cast(Fraction, seed)
    with pytest.raises((TypeError, ValueError)):
        compiler.nth_rational_double_reverse(source, 0)
    with pytest.raises((TypeError, ValueError)):
        compiler.root_double_reverse_band(source, 3, 0, 0, 1)


@pytest.mark.parametrize("degree", [0, -1, 65, True, 1.5])
def test_api_rejects_invalid_root_degree(degree: object) -> None:
    from typing import cast

    compiler = NumberCompiler(shared_cache=False)
    with pytest.raises((TypeError, ValueError)):
        compiler.root_double_reverse_band(Fraction(2), cast(int, degree), 0, 0, 1)
    with pytest.raises((TypeError, ValueError)):
        compiler.nth_root_double_reverse(Fraction(8), cast(int, degree), 0)


@pytest.mark.parametrize("seed", ["2", "1/7", "sqrt(2)", "root(3,2)"])
def test_cli_rejects_negative_tick(
    seed: str, capsys: pytest.CaptureFixture[str]
) -> None:
    args = ["2rev10", "--seed", seed, "--nth", "-1"]
    if seed.startswith(("sqrt(", "root(")):
        args.extend(["--info", "spatial.digit-band", "--spatial-band-count", "1"])
    assert main(args) == 2
    captured = capsys.readouterr()
    assert not captured.out and ">= 0" in captured.err


def test_root_aliases_use_identical_signed_windows_and_refusals() -> None:
    compiler = NumberCompiler(shared_cache=False)
    for start in (-2, 0, 3):
        assert compiler.sqrt_double_reverse_band(Fraction(2), 4, start, 7) == (
            compiler.root_double_reverse_band(Fraction(2), 2, 4, start, 7)
        )
    with pytest.raises(ValueError, match="physical tick"):
        compiler.nth_root_double_reverse(Fraction(2), 3, -1)
    with pytest.raises(BudgetExhausted):
        compiler.nth_rational_double_reverse(Fraction(127, 2), 2, max_state_bits=7)


def test_cli_root_check_is_query_local_and_preserves_work_refusal(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    from number_compiler.sequences.double_reverse import radix_window

    original = radix_window.integer_root
    calls: list[tuple[int, int]] = []

    def counted(value: int, degree: int) -> int:
        calls.append((value, degree))
        return original(value, degree)

    monkeypatch.setattr(radix_window, "integer_root", counted)
    argv = [
        "3rev6",
        "--seed",
        "root(3,2)",
        "--nth",
        "0",
        "--format",
        "json",
        "--spatial-band-start",
        "0",
        "--spatial-band-count",
        "6",
    ]
    assert main(argv) == 0
    packet = json.loads(capsys.readouterr().out)
    assert packet["info"]["spatial.digit-band"]["digits"] == [1, 1, 3, 2, 0, 5]
    # Two roots authenticate the original fraction; one obtains the scaled window.
    assert len(calls) == 3
    calls.clear()
    assert main([*argv, "--max-radix-work", "1"]) == 2
    assert "radix work limit" in capsys.readouterr().out
    assert len(calls) == 2
    calls.clear()
    assert main(argv) == 0
    capsys.readouterr()
    assert len(calls) == 3


def test_direct_root_query_remains_independent_after_cli(
    capsys: pytest.CaptureFixture[str],
) -> None:
    assert main(["2rev10", "--seed", "sqrt(4)", "--nth", "0"]) == 0
    capsys.readouterr()
    with pytest.raises(ValueError, match="perfect-square"):
        NumberCompiler().root_double_reverse_band(Fraction(4), 2, 0, 0, 1)


@pytest.mark.parametrize(
    ("seed", "start", "digit", "expected_calls"),
    (
        ("root(3,2)", 0, 1, 2),
        ("root(3,100000000000)", -3, 4, 2),
        ("root(3,2)", 1, 2, 3),
        ("root(3,2/3)", 0, 0, 3),
    ),
)
def test_cli_root_window_reuses_only_matching_integer_floor(
    seed: str,
    start: int,
    digit: int,
    expected_calls: int,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    from number_compiler.sequences.double_reverse import radix_window

    original = radix_window.integer_root
    calls: list[tuple[int, int]] = []

    def counted(value: int, degree: int) -> int:
        calls.append((value, degree))
        return original(value, degree)

    monkeypatch.setattr(radix_window, "integer_root", counted)
    assert (
        main(
            [
                "2rev10",
                "--seed",
                seed,
                "--nth",
                "0",
                "--format",
                "json",
                "--info",
                "spatial.digit-band",
                "--spatial-band-start",
                str(start),
                "--spatial-band-count",
                "1",
            ]
        )
        == 0
    )
    response = json.loads(capsys.readouterr().out)
    assert response["info"]["spatial.digit-band"]["digits"] == [digit]
    assert len(calls) == expected_calls
