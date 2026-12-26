"""Instrument stable padded readers without changing their source authority."""

from collections.abc import Callable
from typing import Protocol, cast

import pytest

from number_compiler.resources.ledger import ResourceLedger
from tests.support.private_attributes import private_test_attribute


class _BandTerm(Protocol):
    @property
    def resource_ledger(self) -> ResourceLedger: ...

    def read_digit_band(self, start: int, count: int) -> tuple[int, ...]: ...


def record_padded_reads(
    monkeypatch: pytest.MonkeyPatch, owner: object, name: str
) -> list[int]:
    """Wrap the actual reader constructor and count each ordered lookup."""
    visits: list[int] = []
    original = cast(
        Callable[..., Callable[[int], int]], private_test_attribute(owner, name)
    )

    def reader(*args: object, **kwargs: object) -> Callable[[int], int]:
        read = original(*args, **kwargs)

        def counted(position: int) -> int:
            visits.append(position)
            return read(position)

        return counted

    monkeypatch.setattr(owner, name, reader)
    return visits


def assert_ordered_band(
    term: _BandTerm,
    expected: tuple[int, ...],
    start: int,
    count: int,
    visits: list[int],
) -> None:
    """Require refusal before reads and one visit per needed source column."""
    with pytest.raises(ValueError):
        term.read_digit_band(start, 0)
    assert visits == []
    assert term.read_digit_band(start, count) == expected[start : start + count]
    assert len(visits) == count + 2
    assert visits == list(range(visits[0], visits[0] + count + 2))
    assert term.resource_ledger.counters["reflected_strip_contact_band_hits"] == 1
