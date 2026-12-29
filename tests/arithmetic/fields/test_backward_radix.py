"""Backward digits remain bound to the reduced source and ordered seams."""

from fractions import Fraction
from types import SimpleNamespace
from typing import Any, TypedDict, cast

import pytest

from number_compiler import kernels
from number_compiler.arithmetic.fields.backward_radix import (
    backward_radix_work_bound,
    checked_backward_band,
)
from tests.support.backward_radix import proposal
from tests.support.radix_physical_cut import coprime_geometries


class _Limits(TypedDict):
    max_period: int
    max_state_bits: int
    max_work: int


def test_missing_backend_is_cached_and_failures_are_not(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    calls: list[int] = []

    def missing(name: str) -> None:
        calls.append(1)
        raise ModuleNotFoundError(name=name)

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(kernels, "import_module", missing)
    for _ in range(2):
        assert checked_backward_band(Fraction(1, 7), 10, 0, 2, max_work=1000) is None
    assert len(calls) == 1

    def broken(name: str) -> None:
        calls.append(1)
        raise ModuleNotFoundError("nested native dependency", name="nested_dependency")

    monkeypatch.setattr(kernels, "import_module", broken)
    for _ in range(2):
        with pytest.raises(ModuleNotFoundError, match="nested native dependency"):
            checked_backward_band(Fraction(1, 7), 10, 0, 2, max_work=1000)
    assert len(calls) == 3


@pytest.mark.parametrize("radix", (6, 8, 10, 14))
@pytest.mark.parametrize("start", (0, 1, 31, 2**40 + 17))
def test_checked_backward_band_matches_source(
    radix: int, start: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(
        kernels,
        "reverse_quotients_module",
        lambda: SimpleNamespace(backward_radix_band=proposal),
    )
    source = Fraction(3, 11)
    result = checked_backward_band(source, radix, start, 12, max_work=100_000)
    assert result is not None and result.source == source
    forward = 3 * pow(radix, start, 11) % 11
    assert forward * result.initial_remainder % 11 == 9
    state = result.initial_remainder
    for digit in result.digits:
        prior = state * pow(radix, -1, 11) % 11
        assert radix * prior == state + 11 * digit
        state = prior
    assert result.final_remainder == state and result.digit_steps == 12


def test_backward_declines_before_backend_for_nonperiodic_or_unfunded(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden() -> None:
        raise AssertionError("declined source reached backend")

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(kernels, "reverse_quotients_module", forbidden)
    for source, radix, work in (
        (Fraction(1, 6), 10, 100_000),
        (Fraction(2), 10, 100_000),
        (Fraction(3, 11), 10, 1),
        (Fraction(1, 2**31 + 1), 10, 100_000),
    ):
        assert checked_backward_band(source, radix, 0, 8, max_work=work) is None
    assert checked_backward_band(Fraction(3, 11), 10, 0, 4097, max_work=100_000) is None
    assert checked_backward_band(Fraction(3, 11), 37, 0, 8, max_work=100_000) is None


@pytest.mark.parametrize("field", (0, 1, 2, 3, 4, 5, 6))
def test_backward_rejects_forged_packet(
    field: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    def altered(*args: int) -> tuple[object, ...]:
        packet = list(proposal(*args))
        if field == 0:
            data = packet[0]
            assert isinstance(data, bytes)
            digits = bytearray(data)
            digits[0] = (digits[0] + 1) % args[2]
            packet[0] = bytes(digits)
        else:
            value = packet[field]
            assert type(value) is int
            packet[field] = value + 1
        return tuple(packet)

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(
        kernels,
        "reverse_quotients_module",
        lambda: SimpleNamespace(backward_radix_band=altered),
    )
    with pytest.raises(ValueError, match="backward radix"):
        checked_backward_band(Fraction(3, 11), 10, 5, 8, max_work=100_000)


def test_public_work_bound_is_the_native_admission_boundary(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    calls: list[int] = []

    def counted(
        a: int, q: int, radix: int, start: int, count: int
    ) -> tuple[object, ...]:
        calls.append(1)
        return proposal(a, q, radix, start, count)

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(
        kernels,
        "reverse_quotients_module",
        lambda: SimpleNamespace(backward_radix_band=counted),
    )
    bound = backward_radix_work_bound(8, 5, 11)
    assert checked_backward_band(Fraction(3, 11), 10, 5, 8, max_work=bound - 1) is None
    assert not calls
    assert checked_backward_band(Fraction(3, 11), 10, 5, 8, max_work=bound) is not None
    assert calls == [1]


def test_forward_signed_residue_derives_tail_and_checks_caps() -> None:
    from number_compiler.arithmetic.fields.backward_radix import (
        ForwardRadixResidue,
        forward_radix_residue,
    )

    def issue(
        source: Fraction, multiplier: int, radix: int, digits: int = 4
    ) -> ForwardRadixResidue:
        return forward_radix_residue(
            source, multiplier, radix, digits, max_state_bits=100, max_work=1_000_000
        )

    for radix in (5, 8, 10, 14):
        result = issue(Fraction(-7, 3), 1, radix)
        assert (3 * result.residue + 7) % radix**4 == 0
        assert result.tail == "periodic"
        assert result.quotient == (Fraction(-7, 3) - result.residue) / radix**4
        multiplied = issue(Fraction(-7, 3), 3, radix, 1)
        assert multiplied.tail == "maximal"
        assert multiplied.quotient == (-7 - multiplied.residue) // radix
    assert issue(Fraction(-7, 3), 3, 10, 1).quotient == -1
    assert issue(Fraction(13), 1, 10, 1).tail == "zero"
    assert issue(Fraction(13), 1, 10, 1).quotient == 1
    assert issue(Fraction(3), 1, 10, 1).quotient == 0
    assert issue(Fraction(-17), 1, 10, 1).quotient == -2
    assert issue(Fraction(-17), 1, 10, 1).tail == "maximal"
    base_six = issue(Fraction(1, 7), 1, 6)
    assert (7 * base_six.residue - 1) % 6**4 == 0
    assert issue(Fraction(1, 2), 2, 10).tail == "zero"
    with pytest.raises(TypeError, match="exact fraction"):
        issue(cast(Any, object()), 1, 10)
    for source, radix in ((Fraction(1, 2), 10), (Fraction(1, 3), 6)):
        with pytest.raises(ValueError, match="not a radix unit"):
            issue(source, 1, radix)
    with pytest.raises(ValueError, match="zero or unresolved"):
        issue(Fraction(10), 1, 10, 1)
    with pytest.raises(ValueError, match="state cap"):
        forward_radix_residue(
            Fraction(-7, 3), 3, 10, 4, max_state_bits=3, max_work=1_000_000
        )
    with pytest.raises(ValueError, match="work cap"):
        forward_radix_residue(Fraction(-7, 3), 3, 10, 4, max_state_bits=100, max_work=1)


def test_paired_rational_radix_period_and_signed_stream() -> None:
    from number_compiler.arithmetic.fields.backward_radix import (
        paired_rational_radix_source,
    )

    limits: _Limits = {"max_period": 10, "max_state_bits": 1024, "max_work": 10_000_000}
    decimal = paired_rational_radix_source(Fraction(4, 3), 10, 3, 1, **limits)
    assert decimal.integer_width == 1
    assert decimal.period == (3,)
    assert decimal.lsf_source == Fraction(-7, 3)
    assert (decimal.multiplied.residue, decimal.multiplied.quotient) == (
        3,
        Fraction(-1),
    )
    assert decimal.multiplied.tail == "maximal"
    odd = paired_rational_radix_source(Fraction(4, 3), 5, 3, 1, **limits)
    assert odd.period == (1, 3)
    assert odd.lsf_source == Fraction(-7, 3)
    assert odd.multiplied.quotient == -2
    assert odd.multiplied.tail == "maximal"
    cyclic = paired_rational_radix_source(Fraction(1, 7), 10, 2, 1, **limits)
    assert cyclic.integer_width == 0
    assert cyclic.period == (1, 4, 2, 8, 5, 7)
    assert cyclic.multiplied.tail == "periodic"
    with pytest.raises(ValueError, match="pure nonzero period"):
        paired_rational_radix_source(Fraction(1, 6), 10, 2, 1, **limits)
    with pytest.raises(ValueError, match="pure nonzero period"):
        paired_rational_radix_source(Fraction(1, 2), 10, 2, 1, **limits)
    with pytest.raises(ValueError, match="period exceeds cap"):
        paired_rational_radix_source(
            Fraction(1, 7),
            10,
            2,
            1,
            max_period=5,
            max_state_bits=1024,
            max_work=10_000_000,
        )
    with pytest.raises(ValueError, match="work cap"):
        paired_rational_radix_source(
            Fraction(4, 3),
            10,
            3,
            1,
            max_period=10,
            max_state_bits=1024,
            max_work=1,
        )
    with pytest.raises(ValueError, match="state cap"):
        paired_rational_radix_source(
            Fraction(4, 3),
            10,
            3,
            1,
            max_period=10,
            max_state_bits=8,
            max_work=10_000_000,
        )


def test_paired_rational_physical_cut_tracks_phase_and_width() -> None:
    from number_compiler.arithmetic.fields.backward_radix import (
        paired_rational_physical_cut,
    )

    limits: _Limits = {
        "max_period": 10,
        "max_state_bits": 4096,
        "max_work": 100_000_000,
    }
    for cut, value in ((1, Fraction(93, 10)), (2, Fraction(993, 100))):
        response = paired_rational_physical_cut(Fraction(4, 3), 10, 3, cut, **limits)
        assert response.first_value == value
        assert response.first_width == 1
        assert response.phase_limit == 10
        assert response.correction == -7
        assert response.approach == "below"
    above = paired_rational_physical_cut(Fraction(28, 3), 10, 3, 1, **limits)
    assert above.first_value == Fraction(117, 10)
    assert above.first_width == 2
    assert above.phase_limit == 10
    assert above.correction == 17
    assert above.approach == "above"
    odd1 = paired_rational_physical_cut(Fraction(4, 3), 5, 3, 1, **limits)
    odd2 = paired_rational_physical_cut(Fraction(4, 3), 5, 3, 2, **limits)
    assert (odd1.first_value, odd1.phase_limit) == (Fraction(18, 5), Fraction(5))
    assert (odd2.first_value, odd2.phase_limit) == (Fraction(243, 25), Fraction(10))
    assert (odd1.phase, odd2.phase) == (1, 0)
    # A two-digit integer verifies that correction uses its fixed-width reversal.
    double = paired_rational_physical_cut(Fraction(37, 3), 10, 3, 2, **limits)
    assert double.first_value == Fraction(9963, 100)
    assert double.source.lsf_source == Fraction(-37, 3)
    with pytest.raises(ValueError, match="physical state cap"):
        paired_rational_physical_cut(
            Fraction(4, 3),
            10,
            3,
            2,
            max_period=10,
            max_state_bits=8,
            max_work=100_000_000,
        )
    with pytest.raises(ValueError, match="physical work cap"):
        paired_rational_physical_cut(
            Fraction(4, 3),
            10,
            3,
            2,
            max_period=10,
            max_state_bits=4096,
            max_work=1,
        )


def test_paired_second_cut_physical_marker_and_endpoint_sides() -> None:
    from number_compiler.arithmetic.fields.backward_radix import (
        paired_rational_second_cut,
    )

    limits: _Limits = {
        "max_period": 10,
        "max_state_bits": 4096,
        "max_work": 100_000_000,
    }
    upper = paired_rational_second_cut(Fraction(4, 3), 10, 3, 2, 2, **limits)
    assert upper.first.first_value == Fraction(993, 100)
    assert upper.value == Fraction(1197, 100)
    assert (upper.lower, upper.upper) == (Fraction(117, 10), Fraction(12))
    assert (upper.endpoint, upper.endpoint_side) == (Fraction(12), "upper")
    lower = paired_rational_second_cut(Fraction(28, 3), 10, 3, 2, 2, **limits)
    assert lower.first.first_value == Fraction(1017, 100)
    assert lower.value == Fraction(21303, 100)
    assert (lower.endpoint, lower.endpoint_side) == (Fraction(213), "lower")
    trimmed = paired_rational_second_cut(Fraction(16, 3), 10, 2, 2, 2, **limits)
    assert trimmed.first.first_value == Fraction(67, 10)
    assert trimmed.low_zero_digits == 1
    assert trimmed.value == Fraction(38, 25)
    assert (trimmed.lower, trimmed.upper) == (Fraction(7, 5), Fraction(8, 5))
    assert (trimmed.endpoint, trimmed.endpoint_side) == (None, "unresolved")
    double = paired_rational_second_cut(Fraction(37, 3), 10, 3, 2, 2, **limits)
    assert double.first.source.lsf_source == Fraction(-37, 3)
    assert double.value == Fraction(11097, 100)
    assert (double.endpoint, double.endpoint_side) == (Fraction(111), "upper")
    for cut in (1, 2, 3, 4):
        odd = paired_rational_second_cut(Fraction(4, 3), 5, 3, cut, 1, **limits)
        original = (4 * 5**cut) // 3
        reverse = 0
        for _ in range(cut + 1):
            original, digit = divmod(original, 5)
            reverse = 5 * reverse + digit
        first = reverse * 3
        reverse = 0
        while first:
            first, digit = divmod(first, 5)
            reverse = 5 * reverse + digit
        assert odd.value == Fraction(reverse * 3, 5**cut)
    with pytest.raises(ValueError, match="2 <= m < radix"):
        paired_rational_second_cut(Fraction(4, 3), 10, 10, 2, 2, **limits)
    with pytest.raises(ValueError, match="second work cap"):
        paired_rational_second_cut(
            Fraction(4, 3),
            10,
            3,
            2,
            2,
            max_period=10,
            max_state_bits=4096,
            max_work=1,
        )


def test_paired_second_cut_reuses_single_issued_residue(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.fields import backward_radix

    original = backward_radix.forward_radix_residue
    calls: list[int] = []

    def counted(
        source: Fraction,
        multiplier: int,
        radix: int,
        digits: int,
        *,
        max_state_bits: int,
        max_work: int,
        allow_zero: bool = False,
    ) -> backward_radix.ForwardRadixResidue:
        calls.append(1)
        return original(
            source,
            multiplier,
            radix,
            digits,
            max_state_bits=max_state_bits,
            max_work=max_work,
            allow_zero=allow_zero,
        )

    monkeypatch.setattr(backward_radix, "forward_radix_residue", counted)
    result = backward_radix.paired_rational_second_cut(
        Fraction(4, 3),
        10,
        3,
        4,
        1,
        max_period=10,
        max_state_bits=4096,
        max_work=100_000_000,
    )
    assert calls == [1]
    assert result.first.source.multiplied.digits == 4
    assert result.endpoint == 12
    with pytest.raises(ValueError, match="width is not stable"):
        backward_radix.paired_rational_second_cut(
            Fraction(1, 3),
            5,
            2,
            1,
            1,
            max_period=10,
            max_state_bits=4096,
            max_work=100_000_000,
        )


def test_paired_physical_bracket_uses_shared_cf_guard(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.fields import backward_radix
    from number_compiler.arithmetic.fields.certified_cf_interval import (
        CFReadoutBudget,
        read_source_interval,
    )

    source = backward_radix.PairedRationalCFSource(
        Fraction(4, 3), 10, 2, 6, 20, 4096, 1_000_000_000
    )
    bounds = source.bracket(4)
    assert bounds == (Fraction(1333, 250), Fraction(2667, 500))
    budget = CFReadoutBudget(4, 2)
    result = read_source_interval(source, 4, 2, budget=budget)
    assert result.coefficients == (5,)
    assert not result.complete
    assert (budget.source_digits, budget.coefficients) == (4, 2)

    # The closed upper endpoint is exactly 12; choosing its open side would
    # authorize a false next reciprocal at an integer boundary.
    edge = backward_radix.PairedRationalCFSource(
        Fraction(4, 3), 10, 3, 6, 20, 4096, 1_000_000_000
    )
    assert edge.bracket(4)[1] == 12
    result = read_source_interval(edge, 4, 1, budget=CFReadoutBudget(4, 1))
    assert result.coefficients == ()
    assert not result.complete
    lower_edge = backward_radix.PairedRationalCFSource(
        Fraction(28, 3), 10, 3, 6, 20, 4096, 1_000_000_000
    )
    assert lower_edge.bracket(4) == (Fraction(213), Fraction(21303, 100))
    result = read_source_interval(lower_edge, 4, 1, budget=CFReadoutBudget(4, 1))
    assert result.coefficients == (213,) and result.complete
    assert result.may_terminate and result.lower == Fraction(100, 3)
    assert result.upper is None

    crossing = backward_radix.PairedRationalCFSource(
        Fraction(55, 7), 10, 3, 6, 20, 4096, 1_000_000_000
    )
    assert crossing.bracket(2) == (Fraction(24, 5), Fraction(51, 10))
    result = read_source_interval(crossing, 2, 1, budget=CFReadoutBudget(2, 1))
    assert result.coefficients == () and not result.complete

    original = backward_radix.paired_rational_second_cut
    calls: list[int] = []

    def counted(
        seed: Fraction,
        radix: int,
        multiplier: int,
        cut: int,
        precision: int,
        *,
        max_period: int,
        max_state_bits: int,
        max_work: int,
        eventual: bool = False,
    ) -> backward_radix.PairedRationalSecondCut:
        calls.append(1)
        return original(
            seed,
            radix,
            multiplier,
            cut,
            precision,
            max_period=max_period,
            max_state_bits=max_state_bits,
            max_work=max_work,
            eventual=eventual,
        )

    monkeypatch.setattr(backward_radix, "paired_rational_second_cut", counted)
    with pytest.raises(ValueError, match="source digit budget"):
        read_source_interval(source, 4, 1, budget=CFReadoutBudget(3, 1))
    assert calls == []
    empty = read_source_interval(source, 4, 0, budget=CFReadoutBudget(0, 0))
    assert empty.coefficients == () and empty.complete
    assert calls == []
    with pytest.raises(ValueError, match="coefficient budget"):
        read_source_interval(source, 4, 2, budget=CFReadoutBudget(4, 1))
    assert calls == []
    with pytest.raises(ValueError, match="paired radix second work cap"):
        no_work = backward_radix.PairedRationalCFSource(
            Fraction(4, 3), 10, 2, 6, 20, 4096, 1
        )
        read_source_interval(no_work, 4, 1, budget=CFReadoutBudget(4, 1))
    assert calls == [1]


def test_paired_cut_cf_is_not_the_canonical_rational_cli_action(
    capsys: pytest.CaptureFixture[str],
) -> None:
    import json

    from number_compiler.api.cli import main
    from number_compiler.arithmetic.fields.backward_radix import PairedRationalCFSource
    from number_compiler.arithmetic.fields.certified_cf_interval import (
        CFReadoutBudget,
        read_source_interval,
    )
    from number_compiler.sequences.double_reverse.rational import radix_repeating_pair

    seed = Fraction(1, 7)
    canonical = radix_repeating_pair(seed, 10, 2, 4096)
    assert canonical == Fraction(37, 65)
    cut = PairedRationalCFSource(seed, 10, 2, 12, 10, 4096, 1_000_000_000)
    lower, upper = cut.bracket(3)
    assert (lower, upper) == (Fraction(142, 25), Fraction(57, 10))
    assert canonical < lower
    result = read_source_interval(cut, 3, 1, budget=CFReadoutBudget(3, 1))
    assert result.coefficients == (5,) and result.complete
    assert canonical.numerator // canonical.denominator == 0
    assert (
        main(
            ["2rev10", "--seed", "1/7", "--nth", "2", "--format", "json"],
            shared_cache=False,
        )
        == 0
    )
    assert json.loads(capsys.readouterr().out)["value"] == "37/65"


@pytest.mark.parametrize(
    ("source", "cut", "preperiod", "period", "phase", "width"),
    [
        (Fraction(1, 6), 2, 1, (6,), 0, 1),
        (Fraction(1, 6), 3, 1, (6,), 0, 1),
        (Fraction(1, 14), 8, 1, (7, 1, 4, 2, 8, 5), 1, 1),
        (Fraction(1, 2), 2, 1, (0,), 0, 0),
        (Fraction(0), 1, 0, (0,), 0, 0),
        (Fraction(4, 3), 2, 0, (3,), 0, 1),
    ],
)
def test_eventual_paired_cut_matches_literal_reversal(
    source: Fraction,
    cut: int,
    preperiod: int,
    period: tuple[int, ...],
    phase: int,
    width: int,
) -> None:
    from number_compiler.arithmetic.fields.backward_radix import (
        paired_rational_physical_cut,
        paired_rational_second_cut,
    )

    limits: _Limits = {
        "max_period": 10,
        "max_state_bits": 4096,
        "max_work": 100_000_000,
    }
    multiplier = 3 if source == Fraction(4, 3) else 2
    from tests.support.radix_physical_cut import literal_physical_cut

    first_literal = literal_physical_cut(source, 10, multiplier, cut)
    second_literal = literal_physical_cut(first_literal, 10, multiplier, cut)
    physical = paired_rational_physical_cut(
        source, 10, multiplier, cut, eventual=True, **limits
    )
    second = paired_rational_second_cut(
        source, 10, multiplier, cut, cut, eventual=True, **limits
    )
    assert physical.first_value == first_literal
    assert physical.source.preperiod == preperiod
    assert physical.source.period == period
    assert physical.phase == phase
    assert physical.first_width == width
    assert second.first == physical
    assert second.value == second_literal
    assert second.lower <= second.value <= second.upper
    if source == Fraction(4, 3):
        assert (second.endpoint, second.endpoint_side) == (Fraction(12), "upper")
        assert second.value == Fraction(1197, 100)


def test_eventual_paired_cut_requires_funded_complete_source_and_stable_width(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.fields import backward_radix

    limits: _Limits = {
        "max_period": 10,
        "max_state_bits": 4096,
        "max_work": 100_000_000,
    }
    with pytest.raises(ValueError):
        backward_radix.paired_rational_physical_cut(Fraction(1, 6), 10, 2, 1, **limits)
    with pytest.raises(ValueError, match="cut must cover the preperiod"):
        backward_radix.paired_rational_physical_cut(
            Fraction(1, 60), 10, 2, 1, eventual=True, **limits
        )
    with pytest.raises(ValueError, match="width is not stable"):
        backward_radix.paired_rational_second_cut(
            Fraction(1, 6), 10, 2, 1, 1, eventual=True, **limits
        )
    with pytest.raises(ValueError, match="width is not stable"):
        backward_radix.paired_rational_second_cut(
            Fraction(999, 1), 10, 2, 1, 1, eventual=True, **limits
        )

    def unexpected(*_args: object, **_kwargs: object) -> object:
        raise AssertionError("source acquisition must not precede work admission")

    monkeypatch.setattr(backward_radix, "paired_rational_radix_source", unexpected)
    with pytest.raises(ValueError, match="work cap"):
        backward_radix.paired_rational_physical_cut(
            Fraction(1, 6),
            10,
            2,
            2,
            eventual=True,
            max_period=10,
            max_state_bits=4096,
            max_work=1,
        )
    with pytest.raises(ValueError, match="work cap"):
        backward_radix.paired_rational_second_cut(
            Fraction(1, 6),
            10,
            2,
            2,
            2,
            eventual=True,
            max_period=10,
            max_state_bits=4096,
            max_work=1,
        )


def test_terminating_phase_at_exact_transient_cap() -> None:
    from number_compiler.arithmetic.fields.backward_radix import (
        paired_rational_second_cut,
    )
    from tests.support.radix_physical_cut import literal_physical_cut

    source = Fraction(1, 100)
    first = literal_physical_cut(source, 10, 3, 2)
    second = literal_physical_cut(first, 10, 3, 2)
    issued = paired_rational_second_cut(
        source,
        10,
        3,
        2,
        2,
        eventual=True,
        max_period=2,
        max_state_bits=4096,
        max_work=100_000_000,
    )
    assert first == Fraction(3, 10) and second == Fraction(9, 100)
    assert issued.first.source.preperiod == 2 and issued.first.source.period == (0,)
    assert issued.first.first_width == 0 and issued.value == second
    assert issued.lower == issued.upper == issued.endpoint == second
    assert issued.endpoint_side == "lower"


def test_exact_transient_cap_never_invents_nonzero_or_unfunded_tail() -> None:
    from number_compiler.arithmetic.fields.backward_radix import (
        paired_rational_second_cut,
    )

    for source, cut in ((Fraction(1, 6), 1), (Fraction(1, 1000), 2)):
        with pytest.raises(ValueError, match="period exceeds cap"):
            paired_rational_second_cut(
                source,
                10,
                3,
                cut,
                cut,
                eventual=True,
                max_period=cut,
                max_state_bits=4096,
                max_work=100_000_000,
            )
    with pytest.raises(ValueError, match="work cap"):
        paired_rational_second_cut(
            Fraction(1, 100),
            10,
            3,
            2,
            2,
            eventual=True,
            max_period=2,
            max_state_bits=4096,
            max_work=1,
        )


def test_early_phase_preserves_fixed_cut_before_period_return() -> None:
    from number_compiler.arithmetic.fields.backward_radix import (
        paired_rational_second_cut,
    )
    from tests.support.radix_physical_cut import (
        coprime_geometries,
        literal_physical_cut,
    )

    for radix, multiplier in coprime_geometries():
        source = Fraction(1, radix**2 + 1)
        first = literal_physical_cut(source, radix, multiplier, 3)
        result = paired_rational_second_cut(
            source,
            radix,
            multiplier,
            3,
            3,
            max_period=4,
            max_state_bits=4096,
            max_work=100_000_000,
            eventual=True,
        )
        assert result.first.first_value == first
        assert result.first.phase == 3 and result.precision == 3
        assert result.value == literal_physical_cut(first, radix, multiplier, 3)
        assert result.lower <= result.value < result.upper < 1


class _PhaseOptions(TypedDict):
    max_state_bits: int
    max_work: int
    eventual: bool


def test_period_envelope_uses_denominator_without_changing_phase() -> None:
    from number_compiler.arithmetic.fields.backward_radix import (
        paired_rational_second_cut,
    )

    options: _PhaseOptions = {
        "max_state_bits": 4096,
        "max_work": 10**12,
        "eventual": True,
    }
    bounded = paired_rational_second_cut(
        Fraction(1, 7), 10, 3, 2, 2, max_period=7, **options
    )
    generous = paired_rational_second_cut(
        Fraction(1, 7), 10, 3, 2, 2, max_period=512, **options
    )
    assert generous == bounded
    assert generous.first.source.period == (1, 4, 2, 8, 5, 7)
    assert generous.first.first_value == Fraction(123, 100)
    assert generous.value == Fraction(963, 100)
    assert (generous.lower, generous.upper, generous.endpoint_side) == (
        Fraction(48, 5),
        Fraction(99, 10),
        "unresolved",
    )
    with pytest.raises(ValueError, match="period exceeds cap"):
        paired_rational_second_cut(Fraction(1, 7), 10, 3, 2, 2, max_period=5, **options)


def test_period_envelope_preserves_maximal_sheet_and_budget_guards(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.fields import backward_radix

    options: _PhaseOptions = {
        "max_state_bits": 4096,
        "max_work": 10**12,
        "eventual": True,
    }
    upper = backward_radix.paired_rational_second_cut(
        Fraction(4, 3), 10, 3, 6, 6, max_period=512, **options
    )
    assert upper.first.source.multiplied.tail == "maximal"
    assert (upper.value, upper.endpoint, upper.endpoint_side) == (
        Fraction(11999997, 1000000),
        Fraction(12),
        "upper",
    )

    def unexpected(*_args: object, **_kwargs: object) -> object:
        raise AssertionError("source acquired before preflight")

    monkeypatch.setattr(backward_radix, "paired_rational_radix_source", unexpected)
    for state, work in ((1, 10**12), (4096, 1)):
        with pytest.raises(ValueError):
            backward_radix.paired_rational_second_cut(
                Fraction(1, 7),
                10,
                3,
                2,
                2,
                max_period=512,
                max_state_bits=state,
                max_work=work,
                eventual=True,
            )


def test_period_envelope_keeps_terminating_and_transient_sources() -> None:
    from number_compiler.arithmetic.fields.backward_radix import (
        paired_rational_second_cut,
    )

    for source, radix, multiplier, cut, expected in (
        (Fraction(0), 10, 3, 2, Fraction(0)),
        (Fraction(1, 100), 10, 3, 2, Fraction(9, 100)),
        (Fraction(1, 6), 8, 3, 2, Fraction(45, 32)),
    ):
        small = paired_rational_second_cut(
            source,
            radix,
            multiplier,
            cut,
            cut,
            eventual=True,
            max_period=max(1, source.denominator),
            max_state_bits=4096,
            max_work=10**12,
        )
        large = paired_rational_second_cut(
            source,
            radix,
            multiplier,
            cut,
            cut,
            eventual=True,
            max_period=512,
            max_state_bits=4096,
            max_work=10**12,
        )
        assert small == large and large.value == expected


@pytest.mark.parametrize(("radix", "multiplier"), coprime_geometries())
def test_period_envelope_all_coprime_geometries(radix: int, multiplier: int) -> None:
    from number_compiler.arithmetic.fields.backward_radix import (
        paired_rational_second_cut,
    )
    from tests.support.radix_physical_cut import literal_physical_cut

    source = Fraction(1, radix**2 + 1)
    kwargs: _PhaseOptions = {
        "max_state_bits": 32768,
        "max_work": 10**15,
        "eventual": True,
    }
    bounded = paired_rational_second_cut(
        source, radix, multiplier, 8, 8, max_period=source.denominator, **kwargs
    )
    generous = paired_rational_second_cut(
        source, radix, multiplier, 8, 8, max_period=512, **kwargs
    )
    first = literal_physical_cut(source, radix, multiplier, 8)
    assert generous == bounded
    assert generous.first.first_value == first
    assert generous.value == literal_physical_cut(first, radix, multiplier, 8)
    assert generous.lower <= generous.value <= generous.upper
