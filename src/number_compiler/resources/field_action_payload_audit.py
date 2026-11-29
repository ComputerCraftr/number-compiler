"""Owner-aware validation for retained algebraic field-action records."""

from __future__ import annotations

from dataclasses import dataclass

from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.payload_contracts import PayloadAuditContractAudit


@dataclass(frozen=True, slots=True)
class FieldActionPayloadAudit:
    approved: frozenset[int]
    invalid: frozenset[tuple[int, int]]


def audit_field_action_payloads(
    ledger: ResourceLedger,
    contracts: PayloadAuditContractAudit | None = None,
) -> FieldActionPayloadAudit:
    """Validate actual arena stores before treating their actions as semantic.

    An action class name alone grants no exemption. The owning arena, ledger,
    registered backing stores, scoped component handles, and bounded arithmetic
    invariants must all agree.
    """
    from number_compiler.resources.symbolic_innovation_payload_audit import (
        audit_symbolic_innovation_payloads,
    )

    innovations = audit_symbolic_innovation_payloads(ledger)
    if contracts is None:
        contracts = ledger.audit_payload_contracts()
    _reverse_approved, reverse_invalid = contracts.family("reverse_add", ledger=ledger)
    collatz_approved, collatz_invalid = contracts.family("collatz", ledger=ledger)
    scoped_approved = innovations.approved | frozenset(
        identity for _, identity in collatz_approved
    )
    scoped_invalid = innovations.invalid | reverse_invalid | collatz_invalid
    return FieldActionPayloadAudit(scoped_approved, scoped_invalid)


__all__ = ["FieldActionPayloadAudit", "audit_field_action_payloads"]
