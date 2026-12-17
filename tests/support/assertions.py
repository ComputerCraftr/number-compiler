"""Shared assertions for observable authority and atomic-publication contracts."""

from __future__ import annotations

import json
from collections.abc import Callable, Iterable, Mapping
from typing import Never, TypeVar

import pytest

from number_compiler.arithmetic.contracts.input_validation import string_keyed_mapping
from number_compiler.resources.ledger import LedgerSnapshot, ResourceLedger
from number_compiler.resources.metric_records import LedgerMetrics

T = TypeVar("T")
MemoKeyT = TypeVar("MemoKeyT")
MemoValueT = TypeVar("MemoValueT")
ReverseKeyT = TypeVar("ReverseKeyT")
ReverseValueT = TypeVar("ReverseValueT")


def assert_no_forbidden_dataclass_fields(
    forbidden: set[str], *groups: Iterable[Mapping[str, object]]
) -> None:
    for records in groups:
        for record_fields in records:
            assert forbidden.isdisjoint(record_fields)


def assert_publication_state_unchanged(
    memo_before: Mapping[MemoKeyT, MemoValueT],
    reverse_before: Mapping[ReverseKeyT, ReverseValueT],
    accounting_before: tuple[int, int],
    *,
    memo_after: Mapping[MemoKeyT, MemoValueT],
    reverse_after: Mapping[ReverseKeyT, ReverseValueT],
    accounting_after: tuple[int, int],
) -> None:
    assert dict(memo_after) == memo_before
    assert dict(reverse_after) == reverse_before
    assert accounting_after == accounting_before


def assert_associative(compose: Callable[[T, T], T], a: T, b: T, c: T) -> T:
    left = compose(compose(a, b), c)
    right = compose(a, compose(b, c))
    assert left == right
    return left


def assert_rejected_atomically(
    ledger: ResourceLedger,
    operation: Callable[[], object],
    error: type[Exception] | tuple[type[Exception], ...],
    *,
    match: str | None = None,
) -> LedgerSnapshot:
    """A rejected operation must retain the complete original ledger snapshot."""
    before = ledger.snapshot()
    with pytest.raises(error, match=match):
        operation()
    assert ledger.snapshot() == before
    return before


def assert_forbidden_payloads_read_only(ledger: ResourceLedger) -> None:
    from number_compiler.resources.payload_audit import audit_registered_payloads

    before = ledger.snapshot()
    audit = audit_registered_payloads(ledger, fresh=True)
    assert audit.forbidden_future_payloads > 0
    assert ledger.snapshot() == before


def assert_mutation_rejected(
    record: object, field: str, value: object, valid: Callable[[object], bool]
) -> None:
    """Restore a forged frozen field even when an independent validator fails."""
    original = getattr(record, field)
    object.__setattr__(record, field, value)
    try:
        assert not valid(record)
    finally:
        object.__setattr__(record, field, original)


def collect_counter_quantities(
    ledger: ResourceLedger, quantities: Mapping[str, int]
) -> LedgerMetrics:
    from number_compiler.resources.metric_collection import collect_ledger_metrics

    for name, value in quantities.items():
        ledger.bump(name, value)
    report = collect_ledger_metrics(ledger)
    for name, value in quantities.items():
        assert getattr(report, name) == value
    return report


def measure_operation(
    ledger: ResourceLedger, operation: Callable[[], object]
) -> tuple[LedgerSnapshot, LedgerSnapshot]:
    before = ledger.snapshot()
    operation()
    return before, ledger.snapshot()


def assert_unallocated_hit(
    ledger: ResourceLedger, before: LedgerSnapshot, counter: str
) -> None:
    assert ledger.entries == before.entries
    assert ledger.nodes == before.nodes
    assert ledger.counters[counter] == before.counters.get(counter, 0) + 1


def assert_clean_payloads(ledger: ResourceLedger) -> None:
    from number_compiler.resources.ownership import audit_execution_ownership
    from number_compiler.resources.payload_audit import audit_registered_payloads

    assert not audit_execution_ownership(ledger).violations
    payloads = audit_registered_payloads(ledger)
    assert (
        payloads.unknown_payloads,
        payloads.forbidden_future_payloads,
        payloads.unbounded_future_integers,
    ) == (0, 0, 0)


def forbid_explicit_lowering(*args: object, **kwargs: object) -> Never:
    """Poison crossing from a point/width observer to explicit lowering."""
    raise AssertionError("point/width crossed an explicit lowering boundary")


def assert_json_budget_refusal(
    capsys: pytest.CaptureFixture[str], message: str = "budget"
) -> str:
    """Verify a JSON-mode CLI budget refusal writes only the refusal packet to stdout."""
    captured = capsys.readouterr()
    assert not captured.err
    refusal = string_keyed_mapping(json.loads(captured.out))
    assert refusal is not None
    assert set(refusal) == {"status", "error"}
    assert refusal["status"] == "budget_exhausted"
    error = string_keyed_mapping(refusal["error"])
    assert error is not None
    actual = error["message"]
    assert isinstance(actual, str) and message in actual
    return actual
