"""A native finite window cannot issue or change certified source digits."""

import sys
from fractions import Fraction
from types import SimpleNamespace
from typing import cast
from unittest.mock import Mock

import pytest

from number_compiler.arithmetic.carry.ordered_radix_response import OrderedRadixResponse
from number_compiler.arithmetic.fields.certified_pi import PiOffset, pi_scaled_floor
from number_compiler.arithmetic.fields.certified_real import (
    CertifiedReal,
    EOffset,
    certified_scaled_floor,
    golden_ratio,
)
from number_compiler.sequences.double_reverse import open_h_pair, radix_window


@pytest.mark.parametrize(
    "radix,multiplier", ((10, 2), (10, 5), (6, 2), (6, 3), (14, 2), (8, 2))
)
def test_native_window_preflight_matches_bounded_abi(
    radix: int, multiplier: int
) -> None:
    # A higher source quotient is valid: it remains part of the checker.
    width, pairs = 8, 2
    encoded = radix ** (width + 1) + 3
    work = 8 * (width + (pairs - 1) * (width - pairs))
    admit = radix_window.native_window_work
    assert admit(encoded, radix, multiplier, width, pairs, work, "little") == work
    assert (
        admit((1 << 192) - 1, radix, multiplier, width, pairs, work, "little") == work
    )
    assert admit(encoded, radix, multiplier, width, pairs, work - 1, "little") is None


@pytest.mark.parametrize(
    "encoded,radix,multiplier,width,pairs,available,byteorder",
    (
        (-1, 10, 2, 8, 2, 1000, "little"),
        (1 << 192, 10, 2, 8, 2, 1000, "little"),
        (True, 10, 2, 8, 2, 1000, "little"),
        (1, 5, 2, 8, 2, 1000, "little"),
        (1, 10, 3, 8, 2, 1000, "little"),
        (1, 10, 0, 8, 2, 1000, "little"),
        (1, 10, 2, 2, 1, 1000, "little"),
        (1, 10, 2, 4099, 1, 1000, "little"),
        (1, 10, 2, 8, 0, 1000, "little"),
        (1, 10, 2, 8, 4, 1000, "little"),
        (1, 10, 2, 8, 2, -1, "little"),
        (1, 10, 2, 8, 2, 1000, "big"),
    ),
)
def test_native_window_preflight_refuses_foreign_abi(
    encoded: int,
    radix: int,
    multiplier: int,
    width: int,
    pairs: int,
    available: int,
    byteorder: str,
) -> None:
    assert (
        radix_window.native_window_work(
            encoded, radix, multiplier, width, pairs, available, byteorder
        )
        is None
    )


def install_window_probe(
    monkeypatch: pytest.MonkeyPatch, corruption: str = ""
) -> list[int]:
    calls: list[int] = []

    def action(
        encoded: int,
        base: int,
        factor: int,
        width: int,
        steps: int = 1,
        compact: bool = False,
    ) -> tuple[object, ...]:
        calls.append(encoded)
        q = encoded
        row = bytearray(width)
        for i in range(width - 1, -1, -1):
            q, row[i] = divmod(q, base)
        result = row
        prefix = width - len(row.lstrip(b"\0")) if compact else 0
        work = 0
        for _ in range(steps):
            prefix = max(0, prefix - 2)
            work += (len(result) - prefix - 1) // 2
            result = OrderedRadixResponse(base, factor).open_window(result)
        if corruption == "source":
            row[0] = (row[0] + 1) % base
        elif corruption == "action":
            result[0] = (result[0] + 1) % base
        return (
            bytes(row),
            q,
            bytes(result),
            width + int(corruption == "work"),
            6 * width,
            work,
            0 if sys.version_info >= (3, 13) else 2,
        )

    def pi_action(
        offset: int,
        base: int,
        exponent: int,
        factor: int,
        width: int,
        steps: int = 1,
        compact: bool = False,
    ) -> object:
        charges: list[int] = []
        encoded = pi_scaled_floor(
            PiOffset(offset), exponent, 4096, charges.append, radix=base
        )
        packet = action(encoded, base, factor, width, steps, compact)
        fields = list(packet)
        if sys.version_info < (3, 13):
            fields[6] = 1
        return (
            *fields,
            sum(charges) + int(corruption == "pi_cost"),
            1,
            6 + int(corruption == "pi_stats"),
        )

    monkeypatch.setattr(
        open_h_pair,
        "reflected_multiply_module",
        lambda: SimpleNamespace(checked_radix_window=action, pi_radix_window=pi_action),
    )
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW", "1")
    return calls


def test_native_window_rejects_wide_source_before_backend_resolution(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    kw = dict(
        max_steps=2, max_state_bits=4096, max_work=1_000_000, radix=10, multiplier=2
    )
    monkeypatch.delenv(
        "NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW", raising=False
    )
    expected = radix_window.root_even_band(Fraction(2), 2, 60, 6, **kw)
    backend = Mock(side_effect=AssertionError("wide source reached native resolver"))
    monkeypatch.setattr(open_h_pair, "reflected_multiply_module", backend)
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW", "1")
    assert radix_window.root_even_band(Fraction(2), 2, 60, 6, **kw) == expected
    backend.assert_not_called()


def test_native_window_preserves_source_above_demanded_width(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    kw = dict(
        max_steps=2, max_state_bits=4096, max_work=1_000_000, radix=10, multiplier=2
    )
    monkeypatch.delenv(
        "NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW", raising=False
    )
    expected = radix_window.root_even_band(PiOffset(120), 2, 0, 6, **kw)
    calls = install_window_probe(monkeypatch)
    assert radix_window.root_even_band(PiOffset(120), 2, 0, 6, **kw) == expected
    assert len(calls) == 1 and calls[0] >= 10**8


@pytest.mark.parametrize(
    "radix,multiplier", [(10, 2), (10, 5), (6, 2), (6, 3), (14, 2)]
)
@pytest.mark.parametrize(
    "source", [PiOffset(120), EOffset(120), golden_ratio(), Fraction(2)]
)
def test_checked_source_window_matches_existing_route(
    monkeypatch: pytest.MonkeyPatch,
    radix: int,
    multiplier: int,
    source: CertifiedReal | Fraction,
) -> None:
    kw = dict(
        max_steps=2,
        max_state_bits=4096,
        max_work=1_000_000,
        radix=radix,
        multiplier=multiplier,
    )
    monkeypatch.delenv(
        "NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW", raising=False
    )
    expected = radix_window.root_even_band(source, 2, 0, 6, **kw)
    calls = install_window_probe(monkeypatch)
    assert radix_window.root_even_band(source, 2, 0, 6, **kw) == expected
    assert len(calls) == 1


@pytest.mark.parametrize("corruption", ("source", "action", "work"))
def test_checked_window_refuses_corruption_and_unfunded_speculation(
    monkeypatch: pytest.MonkeyPatch,
    corruption: str,
) -> None:
    calls = install_window_probe(monkeypatch, corruption)
    monkeypatch.setattr(radix_window, "certified_scaled_floor", Mock(return_value=150))
    kw = dict(max_steps=2, max_state_bits=256, radix=6, multiplier=2)
    with pytest.raises(ValueError, match="checked radix window"):
        radix_window.root_even_band(EOffset(), 2, 0, 3, max_work=100, **kw)
    calls.clear()
    radix_window.root_even_band(EOffset(), 2, 0, 3, max_work=8, **kw)
    assert not calls


@pytest.mark.parametrize(
    "corruption", ("source", "action", "work", "pi_cost", "pi_stats")
)
def test_native_pi_window_rejects_tampering(
    monkeypatch: pytest.MonkeyPatch, corruption: str
) -> None:
    calls = install_window_probe(monkeypatch, corruption)
    with pytest.raises(ValueError, match="(?:checked radix window|native pi)"):
        radix_window.root_even_band(
            PiOffset(120),
            2,
            0,
            6,
            max_steps=2,
            max_state_bits=4096,
            max_work=1_000_000,
            radix=14,
            multiplier=2,
        )
    assert len(calls) == 1


def test_native_pi_window_negative_exponent_uses_pure_source(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    calls = install_window_probe(monkeypatch)
    result = radix_window.root_even_band(
        PiOffset(120),
        2,
        -20,
        5,
        max_steps=2,
        max_state_bits=4096,
        max_work=1_000_000,
        radix=10,
        multiplier=2,
    )
    assert result == (0, 0, 0, 0, 0)
    assert not calls


@pytest.mark.parametrize(
    "radix,multiplier", [(10, 2), (10, 5), (6, 2), (6, 3), (14, 2)]
)
@pytest.mark.parametrize("source", [PiOffset(120), Fraction(2)])
def test_multi_pair_window_checks_cropped_source_and_action(
    monkeypatch: pytest.MonkeyPatch,
    radix: int,
    multiplier: int,
    source: CertifiedReal | Fraction,
) -> None:
    kw = dict(
        max_steps=6,
        max_state_bits=4096,
        max_work=1_000_000,
        radix=radix,
        multiplier=multiplier,
    )
    monkeypatch.delenv(
        "NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW", raising=False
    )
    expected = radix_window.root_even_band(source, 6, 0, 6, **kw)
    calls = install_window_probe(monkeypatch)
    assert radix_window.root_even_band(source, 6, 0, 6, **kw) == expected
    assert len(calls) == 1


@pytest.mark.parametrize("corruption", ("source", "action", "work"))
def test_multi_pair_window_rejects_changed_source_action_and_work(
    monkeypatch: pytest.MonkeyPatch,
    corruption: str,
) -> None:
    calls = install_window_probe(monkeypatch, corruption)
    with pytest.raises(ValueError, match="checked radix window"):
        radix_window.root_even_band(
            PiOffset(120),
            6,
            0,
            6,
            max_steps=6,
            max_state_bits=4096,
            max_work=1_000_000,
            radix=14,
            multiplier=2,
        )
    assert len(calls) == 1


def test_multi_pair_work_limit_refuses_before_native_or_falls_back(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.resources.budget_exhausted import BudgetExhausted

    calls = install_window_probe(monkeypatch)
    kw = dict(max_steps=6, max_state_bits=4096, radix=6, multiplier=2)
    with pytest.raises(BudgetExhausted, match="radix work limit"):
        radix_window.root_even_band(Fraction(2), 6, 0, 6, max_work=200, **kw)
    assert calls == []
    assert radix_window.root_even_band(Fraction(2), 6, 0, 6, max_work=400, **kw) == (
        3,
        3,
        2,
        1,
        1,
        2,
    )
    assert calls == []


def test_variable_width_packed_checker_matches_ordered_triples_and_crops() -> None:
    from random import Random

    from number_compiler.sequences.double_reverse.temporal_packed_diagonal import (
        packed_diagonal_middle,
    )

    def reference_word(digits: bytes) -> int:
        return int("".join(map(str, digits)), 16)

    response = OrderedRadixResponse(10, 2)
    for left in range(10):
        for center in range(10):
            for right in range(10):
                digits = bytes((left, center, right))
                assert packed_diagonal_middle(
                    reference_word(digits), 1, source_width=3
                ) == reference_word(bytes(response.open_window(digits)))
    rng = Random(196)
    for pairs in (2, 3, 6, 12, 32, 64):
        for count in (1, 5, 8, 16, 32, 96):
            digits = bytes(rng.randrange(10) for _ in range(count + 2 * pairs))
            expected = bytearray(digits)
            for _ in range(pairs):
                expected = response.open_window(expected)
            assert packed_diagonal_middle(
                reference_word(digits), pairs, source_width=len(digits)
            ) == reference_word(bytes(expected))


def track_packed_steps(monkeypatch: pytest.MonkeyPatch) -> list[int]:
    from number_compiler.sequences.double_reverse import temporal_packed_diagonal

    packed_calls: list[int] = []
    original = temporal_packed_diagonal.packed_diagonal_middle

    def counted(word: int, steps: int, *, source_width: int) -> int:
        packed_calls.append(steps)
        return original(word, steps, source_width=source_width)

    monkeypatch.setattr(temporal_packed_diagonal, "packed_diagonal_middle", counted)
    return packed_calls


def test_packed_checker_falls_back_to_scalar_when_unfunded(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    native_calls = install_window_probe(monkeypatch)
    packed_calls = track_packed_steps(monkeypatch)
    kw = dict(max_steps=6, max_state_bits=4096, radix=10, multiplier=2)
    assert radix_window.root_even_band(Fraction(2), 6, 0, 6, max_work=1_000, **kw) == (
        0,
        5,
        0,
        9,
        9,
        2,
    )
    assert len(native_calls) == 1 and not packed_calls
    assert radix_window.root_even_band(
        Fraction(2), 6, 0, 6, max_work=1_000_000, **kw
    ) == (0, 5, 0, 9, 9, 2)
    assert len(native_calls) == 2 and len(packed_calls) == 1


def test_funded_packed_checker_accepts_long_pi_cropped_halo(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    kw = dict(max_steps=128, max_state_bits=4096, max_work=10_000_000)
    monkeypatch.delenv(
        "NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW", raising=False
    )
    expected = radix_window.root_even_band(PiOffset(120), 128, -150, 96, **kw)
    nonzero = radix_window.root_even_band(PiOffset(120), 128, -127, 96, **kw)
    assert expected == (0,) * 96
    assert nonzero == (0,) * 93 + (1, 7, 6)
    native_calls = install_window_probe(monkeypatch)
    packed_calls = track_packed_steps(monkeypatch)
    assert radix_window.root_even_band(PiOffset(120), 128, -150, 96, **kw) == expected
    assert len(native_calls) == 1
    assert not packed_calls
    assert radix_window.root_even_band(PiOffset(120), 128, -127, 96, **kw) == nonzero
    assert len(native_calls) == 2
    assert packed_calls == [64]


@pytest.mark.parametrize(
    "radix,multiplier", [(10, 2), (10, 5), (6, 2), (6, 3), (14, 2)]
)
@pytest.mark.parametrize("source", [EOffset(120), golden_ratio()])
def test_shared_real_source_window_is_checked(
    monkeypatch: pytest.MonkeyPatch,
    radix: int,
    multiplier: int,
    source: CertifiedReal,
) -> None:
    kw = dict(
        max_steps=4,
        max_state_bits=4096,
        max_work=1_000_000,
        radix=radix,
        multiplier=multiplier,
    )
    monkeypatch.delenv(
        "NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW", raising=False
    )
    expected = radix_window.root_even_band(source, 4, 0, 6, **kw)
    calls = install_window_probe(monkeypatch)
    incumbent = cast(SimpleNamespace, vars(open_h_pair)["reflected_multiply_module"]())
    real_calls: list[tuple[int, ...]] = []

    def real_action(
        kind: int,
        a: int,
        c: int,
        d: int,
        base: int,
        exponent: int,
        factor: int,
        width: int,
        pairs: int,
    ) -> tuple[object, ...]:
        real_calls.append((kind, a, c, d, base, exponent, factor, width, pairs))
        charges: list[int] = []
        encoded = certified_scaled_floor(
            source, exponent, 4096, charges.append, radix=base
        )
        packet = list(
            incumbent.checked_radix_window(encoded, base, factor, width, pairs)
        )
        if sys.version_info < (3, 13):
            packet[6] = 1
        source_work = (
            (1, 2, 0, 1, 0) if kind == 0 else (1, exponent, exponent, 14 * exponent, 4)
        )
        return (*packet, sum(charges), 1, 6, *source_work)

    monkeypatch.setattr(
        open_h_pair,
        "reflected_multiply_module",
        lambda: SimpleNamespace(
            certified_real_radix_window=real_action,
            checked_radix_window=incumbent.checked_radix_window,
        ),
    )
    assert radix_window.root_even_band(source, 4, 0, 6, **kw) == expected
    assert len(real_calls) == 1 and len(calls) == 1
    assert real_calls[0][0] == int(not isinstance(source, EOffset))


def test_shared_real_source_decline_uses_no_second_native_call(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    kw = dict(
        max_steps=4, max_state_bits=4096, max_work=1_000_000, radix=10, multiplier=2
    )
    monkeypatch.delenv(
        "NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW", raising=False
    )
    expected = radix_window.root_even_band(EOffset(), 4, 0, 6, **kw)
    calls: list[int] = []

    def decline(*_args: int) -> None:
        calls.append(1)
        return None

    def forbidden(*_args: int) -> None:
        raise AssertionError("a declined source made a second native crossing")

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW", "1")
    monkeypatch.setattr(
        open_h_pair,
        "reflected_multiply_module",
        lambda: SimpleNamespace(
            certified_real_radix_window=decline,
            checked_radix_window=forbidden,
        ),
    )
    assert radix_window.root_even_band(EOffset(), 4, 0, 6, **kw) == expected
    assert calls == [1]


@pytest.mark.parametrize(
    "corruption", ("source", "action", "work", "source_cost", "source_counts")
)
def test_shared_real_source_rejects_tampered_proposals(
    monkeypatch: pytest.MonkeyPatch,
    corruption: str,
) -> None:
    source = EOffset(120)
    charges: list[int] = []
    encoded = certified_scaled_floor(source, 7, 4096, charges.append, radix=10)
    calls = install_window_probe(monkeypatch, corruption)
    incumbent = cast(SimpleNamespace, vars(open_h_pair)["reflected_multiply_module"]())

    def proposal(*_args: int) -> tuple[object, ...]:
        packet = list(incumbent.checked_radix_window(encoded, 10, 2, 10, 2))
        if sys.version_info < (3, 13):
            packet[6] = 1
        return (
            *packet,
            sum(charges) + int(corruption == "source_cost"),
            1,
            6,
            1,
            2,
            0,
            0 if corruption == "source_counts" else 1,
            0,
        )

    with pytest.raises(ValueError, match="(?:checked radix window|native real)"):
        open_h_pair.checked_real_radix_window(
            0, 120, 0, 1, 10, 7, 2, 10, encoded, sum(charges), proposal, 2
        )
    assert len(calls) == 1


def test_shared_real_source_work_preflight_keeps_incumbent(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    source = EOffset(120)
    kw = dict(max_steps=4, max_state_bits=4096, max_work=1000, radix=10, multiplier=2)
    monkeypatch.delenv(
        "NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW", raising=False
    )
    expected = radix_window.root_even_band(source, 4, 0, 6, **kw)
    calls: list[str] = []

    def real(*_args: int) -> None:
        calls.append("real")
        return None

    def generic(*_args: int) -> None:
        calls.append("generic")
        return None

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW", "1")
    monkeypatch.setattr(
        open_h_pair,
        "reflected_multiply_module",
        lambda: SimpleNamespace(
            certified_real_radix_window=real,
            checked_radix_window=generic,
        ),
    )
    assert radix_window.root_even_band(source, 4, 0, 6, **kw) == expected
    assert calls == ["generic"]


@pytest.mark.parametrize("radix", (6, 8, 10, 14))
@pytest.mark.parametrize("quotient", (0, 3))
@pytest.mark.parametrize("significant", (10, 640, 641))
def test_checked_window_binds_padded_source_and_quotient(
    radix: int, quotient: int, significant: int
) -> None:
    from number_compiler.arithmetic.carry.ordered_radix_response import (
        OrderedRadixResponse,
    )

    width, pairs = 94 + significant, 32
    digits = bytes(94) + bytes([1] * (significant - 9) + [0, 1, 0, 1, 0, 1, 0, 1, 1])
    encoded = quotient
    for digit in digits:
        encoded = radix * encoded + digit
    output = bytearray(digits)
    response = OrderedRadixResponse(radix, 2)
    for _ in range(pairs):
        output = response.open_window(output)
    issued: list[tuple[tuple[object, ...], bool]] = []

    def issue(*args: int) -> tuple[object, ...]:
        compact = len(args) == 6 and args[5] is True
        prefix = 94 if compact else 0
        physical_pairs = 0
        for step in range(pairs):
            prefix = max(0, prefix - 2)
            physical_pairs += (width - 2 * step - prefix - 1) // 2
        fields: tuple[object, ...] = (
            digits,
            quotient,
            bytes(output),
            width,
            6 * width,
            physical_pairs,
            0 if sys.version_info >= (3, 13) else 2,
        )
        issued.append((fields, compact))
        return fields

    assert open_h_pair.checked_radix_window(
        encoded, radix, 2, width, issue, pairs
    ) == tuple(output)
    ((fields, compact),) = issued
    physical_pairs = cast(int, fields[5])
    if compact:

        def incorrect_count(*_args: int) -> tuple[object, ...]:
            return (*fields[:5], physical_pairs + 1, fields[6])

        with pytest.raises(ValueError, match="invalid checked radix window response"):
            open_h_pair.checked_radix_window(
                encoded, radix, 2, width, incorrect_count, pairs
            )
    with pytest.raises(ValueError, match="source mismatch"):
        open_h_pair.checked_radix_window(encoded + 1, radix, 2, width, issue, pairs)
    altered = bytes([1]) + digits[1:]

    def altered_issue(*_args: int) -> tuple[object, ...]:
        return (altered, *fields[1:])

    with pytest.raises(ValueError, match="source mismatch"):
        open_h_pair.checked_radix_window(encoded, radix, 2, width, altered_issue, pairs)

    # A nonzero invalid byte in zero padding must not disappear with padding.
    for position in (0, 47, 94, width - 1):
        corrupted = bytearray(digits)
        corrupted[position] = radix

        def invalid_issue(
            *_args: int, data: bytes = bytes(corrupted)
        ) -> tuple[object, ...]:
            return (data, *fields[1:])

        with pytest.raises(ValueError, match="invalid checked radix window response"):
            open_h_pair.checked_radix_window(
                encoded, radix, 2, width, invalid_issue, pairs
            )

    corrupted_output = bytes([radix]) + bytes(output[1:])

    def invalid_output(*_args: int) -> tuple[object, ...]:
        return (digits, quotient, corrupted_output, *fields[3:])

    with pytest.raises(ValueError, match="invalid checked radix window response"):
        open_h_pair.checked_radix_window(
            encoded, radix, 2, width, invalid_output, pairs
        )


def test_checked_window_all_zero_source_still_checks_padding() -> None:
    width, pairs, radix = 104, 32, 6
    digits = bytes(width)
    output = bytes(width - 2 * pairs)
    fields: tuple[object, ...] = (
        digits,
        0,
        output,
        width,
        6 * width,
        0,
        0 if sys.version_info >= (3, 13) else 2,
    )

    def issue(*_args: int) -> tuple[object, ...]:
        return fields

    assert open_h_pair.checked_radix_window(0, radix, 2, width, issue, pairs) == tuple(
        output
    )
    corrupted = bytes([0] * 47 + [radix]) + digits[48:]

    def invalid_issue(*_args: int) -> tuple[object, ...]:
        return (corrupted, *fields[1:])

    with pytest.raises(ValueError, match="invalid checked radix window response"):
        open_h_pair.checked_radix_window(0, radix, 2, width, invalid_issue, pairs)


def test_checked_window_zero_padding_is_invalid_in_zero_radix() -> None:
    def issue(*_args: int) -> tuple[object, ...]:
        return (bytes(2), 0, b"", 2, 12, 0, 0 if sys.version_info >= (3, 13) else 2)

    with pytest.raises(ValueError, match="invalid checked radix window response"):
        open_h_pair.checked_radix_window(0, 0, 2, 2, issue)


@pytest.mark.parametrize(
    "radix,multiplier,tail,expected",
    [
        (10, 5, (1, 7, 6), True),
        (10, 2, (9, 9, 9), True),
        (6, 2, (5, 5, 5), True),
        (14, 2, (13, 13, 13), True),
        (6, 3, (0, 0, 1), False),
    ],
)
def test_certified_three_cell_tail_requires_funding_and_rejects_forgery(
    radix: int,
    multiplier: int,
    tail: tuple[int, int, int],
    expected: bool,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    width, pairs = 15, 6
    digits = bytes(width - 3) + bytes(tail)
    encoded = sum(d * radix ** (2 - i) for i, d in enumerate(tail))
    response = OrderedRadixResponse(radix, multiplier)
    literal = bytearray(digits)
    for _ in range(pairs):
        literal = response.open_window(literal)
    assert (not any(literal)) == expected
    transfers = 0 if sys.version_info >= (3, 13) else 2
    fields: tuple[object, ...] = (
        digits,
        0,
        bytes(literal),
        width,
        6 * width,
        27,
        transfers,
    )

    def issue(*_args: int) -> tuple[object, ...]:
        return fields

    reservations: list[int] = []

    def reserve(work: int) -> bool:
        reservations.append(work)
        return True

    original = OrderedRadixResponse.open_window_steps
    calls: list[int] = []

    def tracked(
        self: OrderedRadixResponse,
        source: bytes | bytearray,
        count: int,
        *,
        max_work: int,
    ) -> bytearray:
        calls.append(count)
        return original(self, source, count, max_work=max_work)

    monkeypatch.setattr(OrderedRadixResponse, "open_window_steps", tracked)
    result = open_h_pair.checked_radix_window(
        encoded, radix, multiplier, width, issue, pairs, reserve_certificate=reserve
    )
    assert result == tuple(literal)
    assert reservations == ([] if (radix, multiplier) == (6, 3) else [64 * radix])
    assert bool(calls) != expected
    first_reservation = reservations.copy()
    reservations.clear()
    calls.clear()
    assert open_h_pair.checked_radix_window(
        encoded, radix, multiplier, width, issue, pairs, reserve_certificate=reserve
    ) == tuple(literal)
    assert reservations == first_reservation
    assert bool(calls) != expected
    reservations.clear()
    with pytest.raises(ValueError, match="source mismatch"):
        open_h_pair.checked_radix_window(
            encoded + 1,
            radix,
            multiplier,
            width,
            issue,
            pairs,
            reserve_certificate=reserve,
        )
    assert not reservations

    def corrupt(*_args: int) -> tuple[object, ...]:
        return (digits, 0, bytes([1]) + bytes(literal[1:]), *fields[3:])

    if expected:
        with pytest.raises(ValueError, match="action mismatch"):
            open_h_pair.checked_radix_window(
                encoded,
                radix,
                multiplier,
                width,
                corrupt,
                pairs,
                reserve_certificate=reserve,
            )
    calls.clear()

    def decline(_work: int) -> bool:
        return False

    assert open_h_pair.checked_radix_window(
        encoded, radix, multiplier, width, issue, pairs, reserve_certificate=decline
    ) == tuple(literal)
    assert calls == [pairs]


@pytest.mark.parametrize(
    "radix,multiplier,size", [(10, 5, 4), (10, 2, 8), (6, 2, 12), (14, 2, 5), (6, 3, 4)]
)
def test_zero_frontier_extends_to_source_bound_suffixes(
    radix: int, multiplier: int, size: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    calls = install_window_probe(monkeypatch)
    action = open_h_pair.resolve_checked_radix_window()
    assert action is not None
    encoded = radix**size - 1
    width, pairs = 5 * size, 2 * size
    original = OrderedRadixResponse.open_window_steps
    checks: list[int] = []

    def tracked(
        self: OrderedRadixResponse,
        digits: bytes | bytearray,
        count: int,
        *,
        max_work: int,
    ) -> bytearray:
        checks.append(count)
        return original(self, digits, count, max_work=max_work)

    monkeypatch.setattr(OrderedRadixResponse, "open_window_steps", tracked)
    reserves: list[int] = []

    def reserve(work: int) -> bool:
        reserves.append(work)
        return True

    result = open_h_pair.checked_radix_window(
        encoded, radix, multiplier, width, action, pairs, reserve_certificate=reserve
    )
    assert calls == [encoded]
    if (radix, multiplier) != (6, 3):
        assert result == (0,) * size
        assert not checks and reserves == [64 * radix]
    else:
        assert result is not None
        assert checks == [pairs] and not reserves

    # One fewer initial zero cannot authorize this temporal induction.
    checks.clear()
    reserves.clear()
    shorter = open_h_pair.checked_radix_window(
        encoded,
        radix,
        multiplier,
        width - 1,
        action,
        pairs,
        reserve_certificate=reserve,
    )
    assert shorter is not None
    assert checks == [pairs] and not reserves

    # One fewer pair does not establish the complete frontier induction.
    checks.clear()
    reserves.clear()
    unfinished = open_h_pair.checked_radix_window(
        encoded,
        radix,
        multiplier,
        width,
        action,
        pairs - 1,
        reserve_certificate=reserve,
    )
    assert unfinished is not None
    assert checks == [pairs - 1] and not reserves


def test_closed_zero_frontier_proves_canonical_two_step_law() -> None:
    from collections.abc import Callable

    from tests.support.private_attributes import private_test_attribute

    certificate = cast(
        Callable[[int, int], bool],
        private_test_attribute(open_h_pair, "_zero_frontier_certificate"),
    )
    for radix in range(2, 37):
        for multiplier in range(1, radix + 1):
            if radix % multiplier or not certificate(radix, multiplier):
                continue
            action = OrderedRadixResponse(radix, multiplier)
            for digit in range(radix):
                first = action.open_window(bytes((0, 0, digit)))[0]
                if digit == 0:
                    assert first == 0
                assert action.open_window(bytes((0, 0, first))) == b"\0"
    assert all(certificate(*pair) for pair in ((10, 2), (10, 5), (6, 2), (14, 2)))
    assert not certificate(6, 3)
