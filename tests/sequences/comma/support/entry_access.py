"""Inspect an admitted Comma test lease without replacing its work meters."""

from collections.abc import Callable

from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm
from number_compiler.sequences.comma.source_cycle_store import SourceCycleLease
from tests.support.private_attributes import private_test_attribute


def _work_meter(owner: RankFreeCommaTerm, name: str) -> Callable[[int], None]:
    meter = private_test_attribute(owner, name)
    assert callable(meter)

    def charge(amount: int) -> None:
        result: object = meter(amount)
        assert result is None

    return charge


def entry_test_access(
    owner: RankFreeCommaTerm,
) -> tuple[SourceCycleLease, Callable[[int], None], Callable[[int], None]]:
    """Return the already-issued lease with its original ledger chargers."""
    lease = private_test_attribute(owner, "_lease")
    assert isinstance(lease, SourceCycleLease)
    return lease, _work_meter(owner, "_charge"), _work_meter(owner, "_charge_bits")


def admitted_entry(
    owner: RankFreeCommaTerm,
) -> tuple[SourceCycleLease, Callable[[int], None], Callable[[int], None]]:
    """Admit the public request once before inspecting its lower-level cut."""
    owner.require_certified_public_prefix()
    return entry_test_access(owner)
