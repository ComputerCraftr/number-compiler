"""Source-issued ordered H periods retain both physical phases."""

from fractions import Fraction
from types import FrameType, SimpleNamespace
from typing import cast

import pytest

from number_compiler import kernels
from number_compiler.arithmetic.carry.ordered_radix_response import OrderedRadixResponse
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse import open_h_pair, periodic_h_response
from number_compiler.sequences.double_reverse.radix_window import root_even_band
from tests.validation.reversal.installed_native_periodic_h_fixture import read


def test_two_phase_h_action_checks_source_and_both_boundaries() -> None:
    tail = bytes((9, 4) * 5)
    expected = bytes(24) + bytes((9, 4, 9, 4))
    assert periodic_h_response.bounded_motif_response(tail, 30, 6, 14, 2) == expected
    damaged = tail[:-1] + bytes((5,))
    assert periodic_h_response.bounded_motif_response(damaged, 30, 6, 14, 2) is None
    # Equal digit sum is not ordered source/phase authority.
    assert (
        periodic_h_response.bounded_motif_response(bytes((8, 5) * 5), 30, 6, 14, 2)
        is None
    )
    assert (
        periodic_h_response.bounded_motif_response(bytes((4, 9) * 5), 30, 6, 14, 2)
        is None
    )
    assert periodic_h_response.bounded_motif_response(tail, 6, 6, 14, 2) is None
    assert periodic_h_response.bounded_motif_response(tail, 30, 10, 14, 2) is None
    row = bytearray(bytes(30) + tail)
    action = OrderedRadixResponse(14, 2)
    for _ in range(6):
        row = action.open_window(row)
    assert bytes(row) == expected


@pytest.mark.requires_native
def test_native_periodic_h_response_is_source_bound_and_funded(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    module = kernels.reflected_multiply_module()
    assert module is not None
    kernel = getattr(module, "checked_radix_window", None)
    assert callable(kernel)
    monkeypatch.delenv(
        "NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW", raising=False
    )
    expected = read(20_000)
    assert expected == (0,) * 24 + (9, 4, 9, 4)
    calls: list[tuple[object, ...]] = []
    packets: list[tuple[object, ...]] = []

    def issue(*values: object) -> object:
        calls.append(values)
        packet: object = kernel(*values)
        assert type(packet) is tuple
        result = cast(tuple[object, ...], packet)
        packets.append(result)
        return result

    monkeypatch.setattr(
        open_h_pair,
        "reflected_multiply_module",
        lambda: SimpleNamespace(checked_radix_window=issue),
    )
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW", "1")
    checks: list[int] = []
    original = OrderedRadixResponse.open_window_steps

    def tracked(
        self: OrderedRadixResponse,
        digits: bytes | bytearray,
        pairs: int,
        *,
        max_work: int,
    ) -> bytearray:
        checks.append(pairs)
        return original(self, digits, pairs, max_work=max_work)

    monkeypatch.setattr(OrderedRadixResponse, "open_window_steps", tracked)
    cell_calls: list[bytes] = []
    original_cell = OrderedRadixResponse.open_window

    def tracked_cell(
        self: OrderedRadixResponse, digits: bytes | bytearray
    ) -> bytearray:
        cell_calls.append(bytes(digits))
        return original_cell(self, digits)

    monkeypatch.setattr(OrderedRadixResponse, "open_window", tracked_cell)
    assert read(20_000) == expected
    assert len(calls) == 1 and calls[0][-1] is True and not checks
    assert cell_calls == [bytes((0, 0, 9, 4, 9, 4))]
    assert packets[0][3:6] == (40, 240, 30)
    checks.clear()
    assert read(2500) == expected
    assert len(calls) == 2 and checks == [6]
    calls.clear()
    with pytest.raises(BudgetExhausted):
        read(1)
    assert not calls

    def forged(*values: object) -> object:
        packet: object = kernel(*values)
        assert type(packet) is tuple
        fields = list(cast(tuple[object, ...], packet))
        output = fields[2]
        assert type(output) is bytes
        fields[2] = output[:-1] + bytes((output[-1] ^ 1,))
        return tuple(fields)

    monkeypatch.setattr(
        open_h_pair,
        "reflected_multiply_module",
        lambda: SimpleNamespace(checked_radix_window=forged),
    )
    with pytest.raises(ValueError, match="action mismatch"):
        read(20_000)


@pytest.mark.parametrize(
    ("radix", "multiplier", "motif"),
    ((14, 2, (9, 4, 0)), (6, 2, (4, 3, 1, 2)), (6, 3, (2, 1, 3, 4))),
)
def test_bounded_ordered_motifs_match_literal_cells(
    radix: int, multiplier: int, motif: tuple[int, ...]
) -> None:
    source = bytes(motif * 4)
    action = OrderedRadixResponse(radix, multiplier)
    for pairs in range(2, len(source)):
        expected = bytes(24 - pairs) + source[:-pairs]
        result, scans, checks = periodic_h_response.periodic_response(
            source, 24, pairs, radix, multiplier
        )
        assert result == expected
        assert scans <= 3 * len(source) and checks == len(motif) + 2
        literal = bytearray(bytes(24) + source)
        for _ in range(pairs):
            literal = action.open_window(literal)
        assert bytes(literal) == expected
    damaged = source[:-1] + bytes(((source[-1] + 1) % radix,))
    assert (
        periodic_h_response.periodic_response(damaged, 24, 3, radix, multiplier)[0]
        is None
    )
    assert (
        periodic_h_response.periodic_response(source, 3, 3, radix, multiplier)[0]
        is None
    )


@pytest.mark.requires_native
@pytest.mark.parametrize(
    ("radix", "multiplier", "motif"),
    ((14, 2, (9, 4, 0)), (6, 2, (4, 3, 1, 2)), (6, 3, (2, 1, 3, 4))),
)
def test_native_periodic_motif_producer_and_checker(
    radix: int, multiplier: int, motif: tuple[int, ...]
) -> None:
    module = kernels.reflected_multiply_module()
    assert module is not None
    action = getattr(module, "checked_radix_window", None)
    periodic = getattr(module, "checked_periodic_radix_window", None)
    assert callable(action) and callable(periodic)
    source = bytes(motif * 4)
    encoded = 0
    for digit in source:
        encoded = radix * encoded + digit
    width = 24 + len(source)
    expected = (0,) * 21 + tuple(source[:-3])
    result = open_h_pair.checked_radix_window(
        encoded, radix, multiplier, width, action, 3, reserve_certificate=lambda _: True
    )
    assert result == expected

    def packet_for(value: int) -> tuple[object, ...]:
        packet: object = periodic(value, radix, multiplier, width, 3, True)
        assert type(packet) is tuple
        return cast(tuple[object, ...], packet)

    fields = packet_for(encoded)
    assert fields[5] == fields[9] == len(motif) + 2
    assert fields[10:] == (3, 1, 3)
    damaged = bytearray(source)
    damaged[-1] = (damaged[-1] + 1) % radix
    encoded_bad = 0
    for digit in damaged:
        encoded_bad = radix * encoded_bad + digit
    changed = packet_for(encoded_bad)
    assert changed[9] == len(damaged)
    # Changing the last digit breaks the period in every case. Only the
    # radix-14 word still admits the crop on the very first transition.
    literal = bytes(24) + bytes(damaged)
    stencil = OrderedRadixResponse(radix, multiplier)
    first = stencil.open_window(literal)
    stationary = bytes(first) == literal[1:-1]
    assert stationary == (radix == 14)
    assert changed[10:] == ((3, 1, 3) if stationary else (0, 0, 0))
    assert changed[2] == bytes(stencil.open_window(stencil.open_window(first)))


@pytest.mark.requires_native
@pytest.mark.parametrize(
    ("radix", "multiplier", "motif"),
    ((14, 2, (9, 4, 0)), (6, 2, (4, 3, 1, 2)), (6, 3, (2, 1, 3, 4))),
)
def test_periodic_motif_root_query_dispatch(
    monkeypatch: pytest.MonkeyPatch, radix: int, multiplier: int, motif: tuple[int, ...]
) -> None:
    import sys

    encoded = 0
    for digit in motif * 4:
        encoded = radix * encoded + digit
    source = Fraction(encoded * encoded + 1)
    count = 18 + 4 * len(motif)

    def read() -> tuple[int, ...]:
        return root_even_band(
            source,
            6,
            -count - 2,
            count,
            max_steps=6,
            max_state_bits=4096,
            max_work=20_000,
            radix=radix,
            multiplier=multiplier,
        )

    flag = "NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW"
    monkeypatch.delenv(flag, raising=False)
    expected = read()
    monkeypatch.setenv(flag, "1")
    calls: list[str] = []
    previous = sys.getprofile()

    def trace(_frame: FrameType, event: str, arg: object) -> None:
        name = getattr(arg, "__name__", "")
        if event == "c_call" and name == "checked_periodic_radix_window":
            calls.append(name)

    sys.setprofile(trace)
    try:
        assert read() == expected
    finally:
        sys.setprofile(previous)
    assert calls == ["checked_periodic_radix_window"]
    assert expected == (0,) * 21 + (motif * 4)[:-3]


@pytest.mark.parametrize(
    ("radix", "multiplier", "source", "admitted", "checks"),
    (
        (14, 2, bytes((9, 4) * 5), True, 4),
        (14, 2, bytes((9, 4, 0) * 4), True, 5),
        (14, 2, bytes((9, 4, 1) * 4), False, 5),
        (6, 2, bytes((4, 3, 1, 2) * 4), True, 6),
        (6, 3, bytes((2, 1, 3, 4) * 4), True, 6),
    ),
)
def test_periodic_motif_batch_checks_exact_ordered_cells(
    monkeypatch: pytest.MonkeyPatch,
    radix: int,
    multiplier: int,
    source: bytes,
    admitted: bool,
    checks: int,
) -> None:
    original = OrderedRadixResponse.open_window
    calls: list[bytes] = []

    def observe(self: OrderedRadixResponse, digits: bytes | bytearray) -> bytearray:
        calls.append(bytes(digits))
        return original(self, digits)

    monkeypatch.setattr(OrderedRadixResponse, "open_window", observe)
    result, scans, cells = periodic_h_response.periodic_response(
        source, 24, 3, radix, multiplier
    )
    assert (result is not None) == admitted
    assert cells == checks and scans <= 3 * len(source)
    assert len(calls) == 1 and calls[0] == bytes(2) + source[:checks]
    expected = bytes(24 - 3) + source[:-3]
    if admitted:
        assert result == expected
    action = OrderedRadixResponse(radix, multiplier)
    motif = source[: checks - 2]
    seams = (bytes((0, 0, motif[0])), bytes((0, motif[0], motif[1])))
    cycle = motif + motif[:2]
    triples = (*seams, *(cycle[i : i + 3] for i in range(len(motif))))
    assert original(action, calls[0]) == bytes(
        original(action, triple)[0] for triple in triples
    )


@pytest.mark.requires_native
@pytest.mark.parametrize(
    ("radix", "multiplier", "motif", "changed", "period_scans", "cell_checks"),
    (
        (6, 2, (4, 3, 1, 2), -1, 27, 6),
        (6, 3, (2, 1, 3, 4), -2, 27, 6),
        (14, 2, (9, 4, 0), -3, 19, 5),
    ),
)
def test_native_periodic_h_cli_source_packet_counts(
    radix: int,
    multiplier: int,
    motif: tuple[int, ...],
    changed: int,
    period_scans: int,
    cell_checks: int,
) -> None:
    module = kernels.reflected_multiply_module()
    assert module is not None
    action = getattr(module, "checked_periodic_radix_window", None)
    assert callable(action)
    for damaged in (False, True):
        digits = list(motif * (12 // len(motif)))
        if damaged:
            digits[changed] += 1
        encoded = 0
        for digit in digits:
            encoded = radix * encoded + digit
        raw: object = action(encoded, radix, multiplier, 36, 3, True)
        assert type(raw) is tuple
        packet = cast(tuple[object, ...], raw)
        assert packet[3:5] == (36, 216)
        assert packet[7] == 25
        assert packet[8:13] == (
            27 if damaged else period_scans,
            12 if damaged else cell_checks,
            0 if damaged else 3,
            0 if damaged else 1,
            0 if damaged else 3,
        )
        assert packet[5] == (30 if damaged else cell_checks)
