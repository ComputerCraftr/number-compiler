"""A native open-source proposal must retain source, seam and cap authority."""

from collections.abc import Callable
from fractions import Fraction
from types import SimpleNamespace

import pytest

from number_compiler.kernels import reflected_multiply_module
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse import open_period_source, rational


def _proposal(
    numerator: int, denominator: int, radix: int, multiplier: int, limit: int
) -> tuple[bytes, bytes] | None:
    digits: list[int] = []
    remainder = numerator
    while len(digits) < limit:
        digit, remainder = divmod(radix * remainder, denominator)
        digits.append(digit)
        if remainder == numerator:
            break
    if remainder != numerator or len(digits) < 128:
        return None
    source = bytes(digits)
    window = (0, *digits, digits[0], digits[1])
    divisor = radix // multiplier
    output = bytes(
        (
            multiplier * ((multiplier * middle) % radix + left // divisor)
            + multiplier * ((multiplier * right) % radix + middle // divisor) // radix
        )
        % radix
        for left, middle, right in zip(window, window[1:], window[2:], strict=False)
    )
    return source, output


def _check_source_route(
    monkeypatch: pytest.MonkeyPatch,
    radix: int,
    multiplier: int,
    kernel: Callable[..., object],
) -> None:
    seed = Fraction(1, 257)
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_SOURCE", raising=False)
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", raising=False)
    baseline = rational.radix_repeating_pair(seed, radix, multiplier, 4096)
    calls = 0

    def proposal(*args: int) -> object:
        nonlocal calls
        calls += 1
        return kernel(*args)

    def no_replay(*_args: object) -> tuple[int, int]:
        raise AssertionError("source digit replay on admitted native path")

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_SOURCE", "1")
    monkeypatch.setattr(
        open_period_source,
        "reflected_multiply_module",
        lambda: SimpleNamespace(open_period_source=proposal),
    )
    monkeypatch.setattr(rational, "_next", no_replay)
    assert rational.radix_repeating_pair(seed, radix, multiplier, 4096) == baseline
    assert calls == 1


@pytest.mark.parametrize("radix,multiplier", ((6, 2), (6, 3), (10, 5), (14, 2)))
def test_source_route_checks_one_native_proposal_without_python_digit_replay(
    monkeypatch: pytest.MonkeyPatch, radix: int, multiplier: int
) -> None:
    _check_source_route(monkeypatch, radix, multiplier, _proposal)


def test_source_route_rejects_forged_source_and_seam(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    candidate = _proposal(1, 257, 6, 2, 512)
    assert candidate is not None
    source, output = candidate
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_SOURCE", "1")
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", raising=False)

    def forged(row: bytes, response: bytes) -> SimpleNamespace:
        def kernel(*_args: object) -> tuple[bytes, bytes]:
            return row, response

        return SimpleNamespace(open_period_source=kernel)

    for bad_source, bad_output, message in (
        (bytes([(source[0] + 1) % 6]) + source[1:], output, "source"),
        (b"_" + source[1:], output, "invalid"),
        (b" " + source[1:], output, "invalid"),
        (b"+" + source[1:], output, "invalid"),
        (source, output[:-1] + bytes([(output[-1] + 1) % 6]), "response"),
        (source * 2, output + output[:-1], "first return"),
    ):
        instance = forged(bad_source, bad_output)
        monkeypatch.setattr(
            open_period_source,
            "reflected_multiply_module",
            lambda value=instance: value,
        )
        with pytest.raises(ValueError, match=message):
            rational.radix_repeating_pair(Fraction(1, 257), 6, 2, 4096)


def test_short_preperiod_and_small_cap_never_enter_native(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_SOURCE", "1")
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", raising=False)

    def unexpected() -> object:
        raise AssertionError("short or insufficient source entered native")

    monkeypatch.setattr(open_period_source, "reflected_multiply_module", unexpected)
    for seed in (Fraction(3, 5), Fraction(1, 514)):
        rational.radix_repeating_pair(seed, 6, 2, 4096)
    with pytest.raises(BudgetExhausted):
        rational.radix_repeating_pair(Fraction(1, 257), 6, 2, 128)


def test_missing_backend_skips_repeated_failed_imports(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    seed = Fraction(1, 257)
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_SOURCE", raising=False)
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", raising=False)
    baseline = rational.radix_repeating_pair(seed, 6, 2, 4096)
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_SOURCE", "1")
    calls = 0
    installed = False

    def loader() -> object:
        nonlocal calls
        calls += 1
        return SimpleNamespace(open_period_source=_proposal) if installed else None

    monkeypatch.setattr(open_period_source, "reflected_multiply_module", loader)
    open_period_source.clear_open_period_source_backend()
    try:
        assert rational.radix_repeating_pair(seed, 6, 2, 4096) == baseline
        assert rational.radix_repeating_pair(seed, 6, 2, 4096) == baseline
        assert calls == 1

        def alternate() -> object:
            return SimpleNamespace(open_period_source=_proposal)

        monkeypatch.setattr(open_period_source, "reflected_multiply_module", alternate)
        assert rational.radix_repeating_pair(seed, 6, 2, 4096) == baseline
        assert calls == 1
        monkeypatch.setattr(open_period_source, "reflected_multiply_module", loader)
        installed = True
        open_period_source.clear_open_period_source_backend()
        assert rational.radix_repeating_pair(seed, 6, 2, 4096) == baseline
        assert calls == 2
    finally:
        open_period_source.clear_open_period_source_backend()


def test_backend_import_errors_are_not_cached(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_SOURCE", "1")
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", raising=False)
    calls = 0

    def broken() -> object:
        nonlocal calls
        calls += 1
        raise ModuleNotFoundError("missing native dependency", name="nested")

    monkeypatch.setattr(open_period_source, "reflected_multiply_module", broken)
    open_period_source.clear_open_period_source_backend()
    try:
        for _ in range(2):
            with pytest.raises(ModuleNotFoundError, match="missing native dependency"):
                rational.radix_repeating_pair(Fraction(1, 257), 6, 2, 4096)
        assert calls == 2
    finally:
        open_period_source.clear_open_period_source_backend()


@pytest.mark.parametrize("bits", (8, 127, 767, 768, 769, 1024))
def test_source_route_matches_first_cap_refusal(
    monkeypatch: pytest.MonkeyPatch, bits: int
) -> None:
    seed = Fraction(1, 257)

    def outcome() -> tuple[str, object]:
        try:
            return "value", rational.radix_repeating_pair(seed, 6, 2, bits)
        except BudgetExhausted as error:
            return "budget", str(error)

    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_SOURCE", raising=False)
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", raising=False)
    expected = outcome()
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_SOURCE", "1")
    monkeypatch.setattr(
        open_period_source,
        "reflected_multiply_module",
        lambda: SimpleNamespace(open_period_source=_proposal),
    )
    assert outcome() == expected


@pytest.mark.validation
@pytest.mark.parametrize("radix,multiplier", ((6, 2), (6, 3), (10, 5), (14, 2)))
def test_real_native_period_source_has_one_crossing_and_no_python_replay(
    monkeypatch: pytest.MonkeyPatch, radix: int, multiplier: int
) -> None:
    native = getattr(reflected_multiply_module(), "open_period_source", None)
    if not callable(native):
        pytest.skip("open period source native extension is unavailable")
    _check_source_route(monkeypatch, radix, multiplier, native)
