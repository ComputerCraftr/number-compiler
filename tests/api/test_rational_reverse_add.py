"""Canonical repeating reverse-add has its own exact rational boundary."""

import json
from collections.abc import Callable
from fractions import Fraction
from types import SimpleNamespace
from typing import cast

import pytest

from number_compiler.api.cli import main
from number_compiler.api.number_api import NumberCompiler
from number_compiler.resources.budget_exhausted import BudgetExhausted


@pytest.mark.parametrize(
    ("source", "expected"),
    (
        (Fraction(1, 3), Fraction(2, 3)),
        (Fraction(1, 13), Fraction(37, 91)),
        (Fraction(8, 7), Fraction(794, 91)),
        (Fraction(1, 11), Fraction(1)),
        (Fraction(1, 6), Fraction(5, 6)),
    ),
)
def test_rational_repeat_canonical_cli_api(
    source: Fraction, expected: Fraction, capsys: pytest.CaptureFixture[str]
) -> None:
    compiler = NumberCompiler(shared_cache=False)
    assert compiler.nth_rational_reverse_add(source, 1) == expected
    assert (
        main(
            ["reverse-add", "--seed", str(source), "--nth", "1", "--format", "json"],
            shared_cache=False,
        )
        == 0
    )
    packet = json.loads(capsys.readouterr().out)
    assert packet["family"] == "reverse-add"
    assert packet["value"] == str(expected)


def test_mixed_width_six_digit_truncation() -> None:
    # 1.142857 and its finite reversal 7.582411 approach, but do not equal,
    # the whole-period reverse limit used by the rational action.
    assert Fraction(1_142_857 + 7_582_411, 1_000_000) == Fraction(2_181_317, 250_000)
    assert Fraction(2_181_317, 250_000) < Fraction(794, 91)


@pytest.mark.parametrize("half_width", (1, 31, 513))
def test_reverse_add_neutral_carries_keep_the_incoming_boundary(
    half_width: int,
) -> None:
    from number_compiler.arithmetic.carry.carry_monoid import (
        CarryFn,
        scan_carry_automaton,
    )

    word = (0,) * half_width + (5,) + (9,) * half_width
    coefficients = tuple(a + b for a, b in zip(word, reversed(word), strict=True))
    assert coefficients == (9,) * half_width + (10,) + (9,) * half_width
    result = scan_carry_automaton(coefficients)
    assert result.boundaries == (0,) * (half_width + 1) + (1,) * (half_width + 1)
    assert result.final_effect is CarryFn.CONST1
    neutral = scan_carry_automaton((9,) * (2 * half_width), incoming=1)
    assert neutral.final_effect is CarryFn.ID
    assert neutral.boundaries == (1,) * (2 * half_width + 1)


def _backward_backend(
    calls: list[tuple[int, int, int, int, int]], returned_digits: list[bytes]
) -> Callable[[int, int, int, int, int], tuple[object, ...]]:
    from tests.support.backward_radix import proposal

    def backward(
        a: int, q: int, radix: int, start: int, count: int
    ) -> tuple[object, ...]:
        calls.append((a, q, radix, start, count))
        assert start == 0
        packet = proposal(a, q, radix, start, count)
        returned_digits.append(packet[0])
        return packet

    return backward


@pytest.mark.parametrize(
    ("source", "expected", "boundary", "period", "forward_steps"),
    (
        (Fraction(1, 3), Fraction(2, 3), Fraction(1, 3), 1, 1),
        (Fraction(1, 13), Fraction(37, 91), Fraction(1, 13), 6, 6),
        (Fraction(1, 6), Fraction(5, 6), Fraction(2, 3), 1, 2),
        (Fraction(8, 7), Fraction(794, 91), Fraction(1, 7), 6, 6),
    ),
)
def test_reverse_add_uses_checked_backward_period(
    monkeypatch: pytest.MonkeyPatch,
    source: Fraction,
    expected: Fraction,
    boundary: Fraction,
    period: int,
    forward_steps: int,
) -> None:
    import number_compiler.kernels as kernels
    from number_compiler.sequences.double_reverse import rational

    calls: list[tuple[int, int, int, int, int]] = []
    returned_digits: list[bytes] = []
    original_next = cast(
        Callable[[int, int, int], tuple[int, int]], vars(rational)["_next"]
    )
    forward: list[int] = []

    def step(remainder: int, denominator: int, radix: int) -> tuple[int, int]:
        forward.append(remainder)
        return original_next(remainder, denominator, radix)

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(
        kernels,
        "reverse_quotients_module",
        lambda: SimpleNamespace(
            backward_radix_band=_backward_backend(calls, returned_digits)
        ),
    )
    monkeypatch.setattr(rational, "_next", step)
    assert (
        NumberCompiler(shared_cache=False).nth_rational_reverse_add(source, 1)
        == expected
    )
    assert calls == [(boundary.numerator, boundary.denominator, 10, 0, period)]
    assert len(forward) == forward_steps
    if source == Fraction(1, 13):
        assert returned_digits == [bytes((3, 2, 9, 6, 7, 0))]


def test_reverse_add_backward_source_refuses_tampered_digits(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    import number_compiler.kernels as kernels

    def bad(*_args: object) -> tuple[object, ...]:
        return b"\x04", 1, 1, 1, 2, 0, 1

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(
        kernels,
        "reverse_quotients_module",
        lambda: SimpleNamespace(backward_radix_band=bad),
    )
    with pytest.raises(ValueError, match="backward radix"):
        NumberCompiler(shared_cache=False).nth_rational_reverse_add(Fraction(1, 3), 1)


@pytest.mark.parametrize(
    ("source", "radix", "first", "second", "expected_calls", "expected_digits"),
    (
        (
            Fraction(1, 360),
            12,
            Fraction(2333, 10440),
            Fraction(11693, 10440),
            ((2, 5, 12, 0, 4), (26, 145, 12, 0, 4)),
            (bytes((2, 7, 9, 4)), bytes((10, 9, 1, 2))),
        ),
        (
            Fraction(10, 13),
            10,
            Fraction(73, 91),
            Fraction(145, 91),
            ((10, 13, 10, 0, 6), (73, 91, 10, 0, 6)),
            (bytes((0, 3, 2, 9, 6, 7)), bytes((7, 9, 1, 2, 0, 8))),
        ),
        (
            Fraction(1, 11),
            10,
            Fraction(1),
            Fraction(2),
            ((1, 11, 10, 0, 2),),
            (bytes((9, 0)),),
        ),
        (
            Fraction(8, 7),
            10,
            Fraction(794, 91),
            Fraction(1224, 91),
            ((1, 7, 10, 0, 6), (66, 91, 10, 0, 6)),
            (bytes((7, 5, 8, 2, 4, 1)), bytes((4, 7, 2, 5, 2, 7))),
        ),
    ),
)
def test_backward_period_reissues_preperiod_and_integer_phase(
    monkeypatch: pytest.MonkeyPatch,
    source: Fraction,
    radix: int,
    first: Fraction,
    second: Fraction,
    expected_calls: tuple[tuple[int, int, int, int, int], ...],
    expected_digits: tuple[bytes, ...],
) -> None:
    import number_compiler.kernels as kernels

    calls: list[tuple[int, int, int, int, int]] = []
    digits: list[bytes] = []
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(
        kernels,
        "reverse_quotients_module",
        lambda: SimpleNamespace(backward_radix_band=_backward_backend(calls, digits)),
    )
    compiler = NumberCompiler(shared_cache=False)
    assert compiler.nth_rational_reverse_add(source, 1, base=radix) == first
    calls.clear()
    digits.clear()
    assert compiler.nth_rational_reverse_add(source, 2, base=radix) == second
    assert tuple(calls) == expected_calls
    assert tuple(digits) == expected_digits


def test_backward_period_decline_keeps_bounded_exact_fallback(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    import number_compiler.kernels as kernels
    from number_compiler.sequences.double_reverse import rational

    original_next = cast(
        Callable[[int, int, int], tuple[int, int]], vars(rational)["_next"]
    )
    forward: list[int] = []
    calls: list[int] = []

    def step(remainder: int, denominator: int, radix: int) -> tuple[int, int]:
        forward.append(remainder)
        return original_next(remainder, denominator, radix)

    def decline(*_args: object) -> None:
        calls.append(1)
        return None

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(
        kernels,
        "reverse_quotients_module",
        lambda: SimpleNamespace(backward_radix_band=decline),
    )
    monkeypatch.setattr(rational, "_next", step)
    assert NumberCompiler(shared_cache=False).nth_rational_reverse_add(
        Fraction(1, 13), 1
    ) == Fraction(37, 91)
    assert calls == [1]
    assert len(forward) == 12


def test_finite_marker_and_reissued_phase() -> None:
    compiler = NumberCompiler(shared_cache=False)
    assert compiler.nth_rational_reverse_add(Fraction(1, 2), 1) == 1
    assert compiler.nth_rational_reverse_add(Fraction(1, 11), 2) == 2
    assert compiler.nth_rational_reverse_add(Fraction(1, 3), 2, base=8) == 2


def test_limits_and_invalid_inputs(capsys: pytest.CaptureFixture[str]) -> None:
    compiler = NumberCompiler(shared_cache=False)
    with pytest.raises(ValueError):
        compiler.nth_rational_reverse_add(Fraction(-1, 7), 1)
    with pytest.raises((TypeError, ValueError)):
        compiler.nth_rational_reverse_add(0.5, 1)  # type: ignore[arg-type]
    with pytest.raises(BudgetExhausted):
        compiler.nth_rational_reverse_add(Fraction(8, 7), 1, max_steps=0)
    with pytest.raises(BudgetExhausted):
        compiler.nth_rational_reverse_add(Fraction(8, 7), 1, max_state_bits=8)
    assert (
        main(
            ["reverse-add", "--seed", "1/3", "--nth", "1", "--max-steps", "0"],
            shared_cache=False,
        )
        == 2
    )
    assert main(["reverse-add", "--seed", "196", "--nth", "1"], shared_cache=False) == 0
    assert capsys.readouterr().out.strip().endswith("887")


def test_xor_real_source_requires_two_ticks(capsys: pytest.CaptureFixture[str]) -> None:
    from number_compiler.api.cli_requests import parse_request

    for family in ("xor2rev8", "xor3rev8"):
        with pytest.raises(SystemExit) as failure:
            parse_request([family, "--seed", "1/3", "--nth", "1"])
        assert failure.value.code == 2
        assert "requires exactly two ticks" in capsys.readouterr().err
    assert (
        main(
            ["xor2rev8", "--seed", "1/3", "--nth", "2", "--format", "json"],
            shared_cache=False,
        )
        == 0
    )
    assert json.loads(capsys.readouterr().out)["high_support_certified"] is True


@pytest.mark.parametrize(
    ("source", "first", "second"),
    (
        (Fraction(8, 7), Fraction(794, 91), Fraction(1224, 91)),
        (Fraction(1, 14), Fraction(17, 26), Fraction(149, 182)),
    ),
)
def test_canonical_phase_and_width_reissued_each_tick(
    source: Fraction,
    first: Fraction,
    second: Fraction,
    capsys: pytest.CaptureFixture[str],
) -> None:
    compiler = NumberCompiler(shared_cache=False)
    assert compiler.nth_rational_reverse_add(source, 1) == first
    assert compiler.nth_rational_reverse_add(source, 2) == second
    assert (
        main(["reverse-add", "--seed", str(source), "--nth", "2"], shared_cache=False)
        == 0
    )
    assert capsys.readouterr().out.strip() == str(second)


def test_truncate_once_is_not_canonical_two_tick_reissue() -> None:
    from number_compiler.api.query_types import ReverseAddTermQuery

    compiler = NumberCompiler(shared_cache=False)
    canonical = compiler.nth_rational_reverse_add(Fraction(8, 7), 2)
    for blocks in range(1, 5):
        scale = 10 ** (6 * blocks)
        source = 8 * scale // 7
        result = compiler.nth(ReverseAddTermQuery(2, seed=source))
        assert 910 * result == 15789 * scale - 3140
        assert Fraction(result, scale) != canonical


@pytest.mark.parametrize(
    ("root", "rational", "tick", "expected"),
    (
        ("root(3,1/8)", "1/2", 1, "1"),
        ("root(3,1/8)", "1/2", 2, "11/10"),
        ("root(3,1/343)", "1/7", 2, None),
        ("sqrt(9801)", "99", 1, "198"),
        ("sqrt(9801)", "99", 2, "1089"),
    ),
)
def test_exact_root_uses_existing_reverse_add_source(
    root: str,
    rational: str,
    tick: int,
    expected: str | None,
    capsys: pytest.CaptureFixture[str],
) -> None:
    values: list[str] = []
    for source in (root, rational):
        assert (
            main(
                [
                    "reverse-add",
                    "--seed",
                    source,
                    "--nth",
                    str(tick),
                    "--format",
                    "json",
                ],
                shared_cache=False,
            )
            == 0
        )
        values.append(json.loads(capsys.readouterr().out)["value"])
    assert values[0] == values[1]
    if expected is not None:
        assert values[0] == expected


def test_reverse_add_root_source_enforces_caps(
    capsys: pytest.CaptureFixture[str],
) -> None:
    for flags in (("--max-steps", "0"), ("--max-state-bits", "2")):
        assert (
            main(
                ["reverse-add", "--seed", "root(3,1/8)", "--nth", "1", *flags],
                shared_cache=False,
            )
            == 2
        )
        capsys.readouterr()


def test_reverse_add_band_reads_reissued_endpoint() -> None:
    from number_compiler.arithmetic.contracts.family_identity import FamilyId

    band = NumberCompiler(shared_cache=False).rational_reverse_band
    for radix, tick, expected in (
        (10, 1, Fraction(794, 91)),
        (10, 2, Fraction(1224, 91)),
        (8, 2, Fraction(32, 7)),
    ):
        for start in (-3, 0, 37):
            assert band(
                Fraction(8, 7), tick, start, 8, FamilyId.REVERSE_ADD, base=radix
            ) == tuple(
                int(expected * Fraction(radix) ** i) % radix
                for i in range(start, start + 8)
            )
    assert (
        band(Fraction(1, 2), 0, -4095, 4096, FamilyId.REVERSE_ADD, base=2**4096)
        == (0,) * 4096
    )
    with pytest.raises(ValueError, match="variable source radix"):
        band(Fraction(8, 7), 2, 0, 1, FamilyId.DOUBLE_REVERSE, base=8)


@pytest.mark.parametrize(
    "flags,reason",
    [
        (["--spatial-band-start", "1"], "requires --spatial-band-start"),
        (
            [
                "--spatial-band-count",
                "2",
                "--spatial-band-start",
                "0",
                "--output-base",
                "8",
            ],
            "unsupported option",
        ),
        (
            [
                "--spatial-band-count",
                "2",
                "--spatial-band-start",
                "0",
                "--max-output-bits",
                "7",
            ],
            "--max-output-bits",
        ),
        (
            [
                "--spatial-band-count",
                "2",
                "--spatial-band-start",
                "0",
                "--max-steps",
                "0",
            ],
            "--max-steps",
        ),
    ],
)
def test_exact_reverse_add_band_guards(
    flags: list[str], reason: str, capsys: pytest.CaptureFixture[str]
) -> None:
    assert (
        main(["reverse-add", "--seed", "8/7", "--nth", "2", *flags], shared_cache=False)
        == 2
    )
    output = capsys.readouterr()
    assert not output.out and reason in output.err


@pytest.mark.parametrize("base", (2, 3, 6, 10, 14))
def test_terminating_marker_uses_one_integer_action(
    base: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    from number_compiler.api.query_types import ReverseAddTermQuery, TermQuery

    calls: list[tuple[int, int, int]] = []
    original = NumberCompiler.nth

    def counted(
        owner: NumberCompiler, query: TermQuery, *, max_bits: int = 1_000_000
    ) -> int:
        assert isinstance(query, ReverseAddTermQuery)
        calls.append((query.seed, query.base, query.index))
        return original(owner, query, max_bits=max_bits)

    monkeypatch.setattr(NumberCompiler, "nth", counted)
    compiler = NumberCompiler(shared_cache=False)
    marked = 5
    for _ in range(12):
        part, reverse = marked, 0
        while part:
            part, digit = divmod(part, base)
            reverse = base * reverse + digit
        marked += reverse
    seed = Fraction(5, base)
    assert compiler.nth_rational_reverse_add(
        seed, 12, base, max_state_bits=marked.bit_length()
    ) == Fraction(marked, base)
    assert calls == [(5, base, 12)]
    with pytest.raises(BudgetExhausted, match="max-state-bits"):
        compiler.nth_rational_reverse_add(
            seed, 12, base, max_state_bits=marked.bit_length() - 1
        )


def test_reverse_add_tight_marker_before_fraction_reduction(
    capsys: pytest.CaptureFixture[str],
) -> None:
    args = ["reverse-add", "--seed", "1/2", "--format", "json", "--max-state-bits", "4"]
    # Marked 5 -> 10 -> 11 -> 22. The fixed decimal marker survives 10/10.
    for ticks, value in (("1", "1"), ("2", "11/10")):
        assert main([*args, "--nth", ticks], shared_cache=False) == 0
        assert json.loads(capsys.readouterr().out)["value"] == value
    assert main([*args, "--nth", "3"], shared_cache=False) == 2
    refusal = json.loads(capsys.readouterr().out)
    assert refusal["status"] == "budget_exhausted" and "value" not in refusal
    assert "--max-state-bits" in refusal["error"]["message"]


def test_repeating_reverse_add_transfers_remaining_clock_once(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.api.query_types import ReverseAddTermQuery, TermQuery

    calls: list[TermQuery] = []
    original = NumberCompiler.nth

    def observe(
        owner: NumberCompiler, query: TermQuery, *, max_bits: int = 1_000_000
    ) -> int:
        calls.append(query)
        return original(owner, query, max_bits=max_bits)

    monkeypatch.setattr(NumberCompiler, "nth", observe)
    compiler = NumberCompiler(shared_cache=False)
    assert compiler.nth_rational_reverse_add(Fraction(1, 11), 4) == 8
    assert calls == [ReverseAddTermQuery(3, seed=1, base=10)]


def test_exact_marker_large_radix_cannot_round_away_overflow() -> None:
    compiler = NumberCompiler(shared_cache=False)
    limit = 1 << 60
    base = limit + 1
    seed = Fraction(limit // 2)
    assert (
        compiler.nth_rational_reverse_add(seed - 1, 1, base, max_state_bits=60)
        == limit - 2
    )
    with pytest.raises(BudgetExhausted, match="max-state-bits"):
        compiler.nth_rational_reverse_add(seed, 1, base, max_state_bits=60)
    assert compiler.nth_rational_reverse_add(seed, 1, base, max_state_bits=61) == limit
