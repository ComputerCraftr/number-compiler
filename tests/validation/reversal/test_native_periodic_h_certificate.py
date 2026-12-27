"""Source-issued ordered H periods retain both physical phases."""

from types import SimpleNamespace
from typing import cast

import pytest

from number_compiler import kernels
from number_compiler.arithmetic.carry.ordered_radix_response import OrderedRadixResponse
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse import open_h_pair, periodic_h_response
from tests.validation.reversal.installed_native_periodic_h_fixture import read


def test_two_phase_h_action_checks_source_and_both_boundaries() -> None:
    tail = bytes((9, 4) * 5)
    expected = bytes(24) + bytes((9, 4, 9, 4))
    assert periodic_h_response.two_phase_response(tail, 30, 6, 14, 2) == expected
    damaged = tail[:-1] + bytes((5,))
    assert periodic_h_response.two_phase_response(damaged, 30, 6, 14, 2) is None
    # Equal digit sum is not ordered source/phase authority.
    assert (
        periodic_h_response.two_phase_response(bytes((8, 5) * 5), 30, 6, 14, 2) is None
    )
    assert (
        periodic_h_response.two_phase_response(bytes((4, 9) * 5), 30, 6, 14, 2) is None
    )
    assert periodic_h_response.two_phase_response(tail, 6, 6, 14, 2) is None
    assert periodic_h_response.two_phase_response(tail, 30, 10, 14, 2) is None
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
    assert cell_calls == [
        bytes((0, 0, 9)),
        bytes((0, 9, 4)),
        bytes((4, 9, 4)),
        bytes((9, 4, 9)),
    ]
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
