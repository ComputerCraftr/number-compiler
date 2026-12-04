"""P0 checks for shipped Antihydra observation and payload contracts."""

from __future__ import annotations

import pytest

from number_compiler.resources.payload_audit import audit_registered_payloads
from number_compiler.sequences.antihydra.observers import SpaceTimeProjection
from number_compiler.sequences.antihydra.runtime import run

pytestmark = pytest.mark.validation


def test_spacetime_reads_retained_powered_support_without_macro_rediscovery() -> None:
    result = run(64)
    SpaceTimeProjection(result, 2, 2, -1, 1, 3, 100000).evaluate()
    assert result.ledger.counters.get("observer_macro_discovery_steps", 0) == 0, (
        "P0: demanded event support still rediscovers the macro section stream"
    )


def test_retained_cylinders_pass_shared_payload_admission() -> None:
    result = run(64)
    audit = audit_registered_payloads(result.ledger)
    assert (
        audit.forbidden_future_payloads,
        audit.unbounded_future_integers,
        audit.unknown_payloads,
    ) == (0, 0, 0), f"P0: Antihydra retained payload admission is incomplete: {audit}"
