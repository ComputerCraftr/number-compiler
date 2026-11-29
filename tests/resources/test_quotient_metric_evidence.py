"""Canonical-normal-form hits are distinct from parent and late interner work."""

from dataclasses import fields
from typing import Never

import pytest

from number_compiler.arithmetic.contracts.semantic_identity import SemanticIdentity
from number_compiler.arithmetic.functions.finite_function_types import (
    BOOL,
    FunctionSignature,
)
from number_compiler.arithmetic.functions.semantic_functions import (
    SemanticFunctionArena,
)
from number_compiler.hashlife.interfaces.diamond_quotient import (
    DiamondQuotientArena,
)
from number_compiler.hashlife.interfaces.semantic_structures import (
    COMPONENT_ROLES,
    MacroComponents,
    MacroInterface,
)
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_collection import (
    collect_ledger_metrics,
    ledger_metric_values,
)


def test_early_normal_form_counter_is_reported_from_actual_work_without_new_retention(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    ledger = ResourceLedger()
    functions = SemanticFunctionArena(ledger)
    arena = DiamondQuotientArena(functions)
    signature = FunctionSignature((), BOOL)
    zero, one = functions.atom(signature, 0), functions.atom(signature, 1)
    interface = arena.intern_interface(
        MacroInterface(
            SemanticIdentity("metric-fixture", ("finite-constant",)),
            (),
            (BOOL,) * len(COMPONENT_ROLES),
            one,
        )
    )
    quotient = arena.intern(
        interface, MacroComponents(*(zero for _ in COMPONENT_ROLES))
    )
    normalized = arena.resolve(quotient).components
    before = collect_ledger_metrics(ledger)

    def forbidden(*args: object, **kwargs: object) -> Never:
        raise AssertionError("canonical-normal-form hit performed normalization")

    monkeypatch.setattr(arena, "_prepare_normalization", forbidden)
    assert arena.intern(interface, normalized) == quotient
    after = collect_ledger_metrics(ledger)
    assert (
        after.quotient_normal_form_early_hits
        == before.quotient_normal_form_early_hits + 1
    )
    assert (
        after.quotient_complete_normalizations
        == before.quotient_complete_normalizations
    )
    assert (
        after.quotient_semantic_interner_hits == before.quotient_semantic_interner_hits
    )
    assert after.quotient_parent_early_hits == before.quotient_parent_early_hits
    assert after.resource_ledger_entries == before.resource_ledger_entries
    assert after.resource_ledger_nodes == before.resource_ledger_nodes
    assert after.resource_inventory == before.resource_inventory
    assert (
        after.quotient_normal_form_early_hits
        == ledger.counters["quotient_normal_form_early_hits"]
    )
    assert (
        ledger_metric_values(ledger)["quotient_normal_form_early_hits"]
        == after.quotient_normal_form_early_hits
    )
    assert "quotient_normal_form_early_hits" in {item.name for item in fields(after)}
