"""Publication tests distinguish complete semantic results from recipes."""

from __future__ import annotations

from dataclasses import replace
from typing import Never

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.hashlife.interfaces.semantic_structures import (
    COMPONENT_ROLES,
    DiamondQuotientID,
    LocalInterfaceID,
    MacroComponents,
)
from number_compiler.resources.ownership import audit_execution_ownership
from tests.support.assertions import assert_rejected_atomically
from tests.support.diamond_quotient import (
    restricted_setup,
    setup_arena,
    zero_atoms,
)


def forbidden(*args: object, **kwargs: object) -> Never:
    raise AssertionError("warm parent lookup replayed its construction")


def test_complete_macro_name_is_the_same_scoped_semantic_type() -> None:
    assert DiamondQuotientID is LocalInterfaceID


def test_already_masked_atoms_publish_without_another_decision_rewrite(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    ledger, _, arena, port, signature, components, _, _, _ = setup_arena()
    atoms = zero_atoms(arena, port)
    # The independent existing normalization route has the same normal form.
    assert arena.normalize(signature, components) == atoms
    monkeypatch.setattr(arena, "_prepare_normalization", forbidden)
    result = arena.intern(signature, atoms)
    assert arena.resolve(result).components == atoms
    assert arena.normalize(signature, atoms) == atoms
    assert ledger.counters["quotient_atomic_mask_elisions"] == 2


def test_atomic_shortcut_does_not_erase_a_different_validity_domain() -> None:
    from number_compiler.hashlife.interfaces.atomic_quotient_normalization import (
        atomic_product_is_masked,
    )

    _, _, arena, port, signature, _, _, _, variable = setup_arena()
    atoms = zero_atoms(arena, port)
    interface = replace(arena.interface(signature), admissible=variable)
    restricted = arena.intern_interface(interface)
    assert not atomic_product_is_masked(arena, interface, atoms)
    normalized = arena.normalize(restricted, atoms)
    assert normalized != atoms
    assert arena.normalize(restricted, normalized) == normalized


def test_equal_semantics_from_different_derivations_share_complete_quotient() -> None:
    _, functions, arena, _, signature, components, zero, one, variable = setup_arena()
    complement = functions.ite(variable, zero, one)
    alias = functions.ite(complement, zero, one)
    left = arena.intern(signature, replace(components, output=variable))
    right = arena.intern(signature, replace(components, output=alias))
    assert variable == alias
    assert left == right


def test_equal_boundary_exits_cannot_merge_different_output_semantics() -> None:
    _, _, arena, _, signature, components, _, one, variable = setup_arena()
    a = arena.intern(signature, replace(components, output=one))
    b = arena.intern(signature, replace(components, output=variable))
    assert (
        arena.resolve(a).components.boundary_left
        == arena.resolve(b).components.boundary_left
    )
    assert a != b


@pytest.mark.parametrize("role", COMPONENT_ROLES)
def test_every_complete_semantic_component_participates_in_identity(role: str) -> None:
    _, _, arena, _, signature, components, _, one, _ = setup_arena()
    original = arena.intern(signature, components)
    changed = arena.intern(
        signature,
        MacroComponents(
            *(
                one if name == role else value
                for name, value in zip(
                    COMPONENT_ROLES, components.functions(), strict=True
                )
            )
        ),
    )
    assert changed != original


def test_inadmissible_boundary_assignments_do_not_split_equivalence() -> None:
    _, functions, arena, _, signature, components, zero, one, variable = setup_arena()
    allowed = functions.ite(variable, zero, one)
    restricted = arena.intern_interface(
        replace(arena.interface(signature), admissible=allowed)
    )
    assert arena.intern(restricted, components) == arena.intern(
        restricted, replace(components, output=variable)
    )


def test_pre_normalized_alias_memo_skips_repeat_reduction(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    ledger, arena, restricted, components, alias = restricted_setup()
    canonical = arena.intern(restricted, components)
    assert arena.intern(restricted, alias) == canonical
    before = ledger.snapshot()
    monkeypatch.setattr(arena, "_prepare_normalization", forbidden)
    assert arena.intern(restricted, alias) == canonical
    assert (ledger.entries, ledger.nodes) == (before.entries, before.nodes)
    assert ledger.counters["quotient_normalization_memo_hits"] == 1


def test_normalization_memo_eviction_preserves_semantic_identity() -> None:
    ledger, arena, restricted, _unused_components_binding, alias = restricted_setup()
    quotient = arena.intern(restricted, alias)
    evicted = ledger.evict_query_memos()
    assert evicted
    assert arena.intern(restricted, alias) == quotient
    assert not audit_execution_ownership(ledger).violations


def test_normalization_alias_reservation_is_atomic() -> None:
    ledger, arena, restricted, components, alias = restricted_setup()
    canonical = arena.intern(restricted, components)
    ledger.tighten_limits(None, ledger.entries)
    before = ledger.snapshot()
    with pytest.raises(BlockContextBudgetExceeded):
        arena.intern(restricted, alias)
    assert (ledger.entries, ledger.nodes) == (before.entries, before.nodes)
    assert arena.resolve(canonical).signature == restricted


@pytest.mark.parametrize(
    "field,value",
    (("local_id", True), ("local_id", 0.0), ("kind", "semantic-function")),
)
def test_component_early_hit_validates_all_handles_before_lookup(
    field: str, value: bool | float | str
) -> None:
    ledger, _, arena, _, signature, components, _, _, _ = setup_arena()
    quotient = arena.intern(signature, components)
    canonical = arena.resolve(quotient).components
    original = canonical.output
    forged = object.__new__(type(original))
    for name in ("owner", "kind", "local_id"):
        object.__setattr__(
            forged, name, value if field == name else getattr(original, name)
        )
    assert_rejected_atomically(
        ledger,
        lambda: arena.intern(signature, replace(canonical, output=forged)),
        ValueError,
    )
