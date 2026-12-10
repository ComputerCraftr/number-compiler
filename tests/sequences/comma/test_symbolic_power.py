"""Exact skew squaring consumes completed columns, never point trajectories."""

from __future__ import annotations

from collections.abc import Mapping
from types import MappingProxyType
from typing import Protocol, cast

import pytest

from devtools.experiments.comma.comma_b1_source_continuation import (
    canonical_roots,
    production_semantic_owner,
)
from number_compiler.arithmetic.contracts.scoped_handles import ArenaToken
from number_compiler.arithmetic.functions.semantic_functions import (
    SemanticFunctionArena,
)
from number_compiler.resources.ledger import OwnedMemo, ResourceLedger
from number_compiler.sequences.comma import return_scope_observer, semantic_power
from number_compiler.sequences.comma.domain import canonical_offset_orbit
from number_compiler.sequences.comma.semantic_continuation import (
    ContinuationID,
    SemanticAction,
    SemanticContinuation,
)
from number_compiler.sequences.comma.semantic_power import SymbolicDecadePowers


class _PowerBinding(Protocol):
    labels: tuple[int, ...]


def _memo(powers: SymbolicDecadePowers, attribute: str) -> OwnedMemo[object, object]:
    return cast(OwnedMemo[object, object], object.__getattribute__(powers, attribute))


def _workspace_owner(powers: SymbolicDecadePowers) -> int:
    owner = object.__getattribute__(powers, "_composition_workspace_owner")
    if type(owner) is not int:
        raise AssertionError("composition workspace owner is not an integer")
    return owner


def _lifecycle_flag(powers: SymbolicDecadePowers, name: str) -> bool:
    value = object.__getattribute__(powers, name)
    if type(value) is not bool:
        raise AssertionError("symbolic power lifecycle flag is not Boolean")
    return value


def _synthetic_power_owner() -> SemanticContinuation:
    """Build a tiny exact action fixture without compiling the source graph.

    This fixture checks the power consumer's ordered composition. Full source
    admission and the 46-root differential remain in the explicit exhaustive
    test below.
    """
    roots = canonical_roots()
    owner = ArenaToken("comma-symbolic-power-unit")
    identifiers = tuple(
        ContinuationID(owner, "comma-continuation", index)
        for index in range(len(roots))
    )
    actions: dict[ContinuationID, tuple[SemanticAction, ...]] = {
        identifier: (SemanticAction("stop", stop_j=index % 9),)
        for index, identifier in enumerate(identifiers)
    }
    # At phase zero root 0 crosses to root 1; the next decade sees root 1's
    # phase-one stop. This fixes both chronological order and the +9 offset.
    actions[identifiers[0]] = (
        SemanticAction("live", live_root=roots[1].coordinate, exponent_advance=1),
        SemanticAction("stop", stop_j=2),
    )
    actions[identifiers[1]] = (
        SemanticAction("stop", stop_j=5),
        SemanticAction("stop", stop_j=6),
    )
    actions[identifiers[2]] = (
        SemanticAction("stop", stop_j=2),
        SemanticAction("stop", stop_j=3),
        SemanticAction("live", live_root=roots[1].coordinate, exponent_advance=1),
    )
    return SemanticContinuation(
        ResourceLedger(),
        owner,
        roots,
        MappingProxyType(
            {
                root: len(actions[identifier])
                for root, identifier in zip(roots, identifiers, strict=True)
            }
        ),
        MappingProxyType({}),
        MappingProxyType(dict(zip(roots, identifiers, strict=True))),
        MappingProxyType(actions),
    )


def _reference_levels(
    view: SemanticContinuation, root: int, phase: int, levels: int
) -> tuple[tuple[str, int], ...]:
    """Read one literal continuation through each requested power boundary."""
    results: list[tuple[str, int]] = []
    stopped: tuple[str, int] | None = None
    boundaries = {1 << level for level in range(levels)}
    for elapsed in range(1 << (levels - 1)):
        if stopped is None:
            identifier, _ = view.source_address(view.roots[root])
            action = view.evaluate_id(identifier, (phase + elapsed) % 924)
            if action.kind == "stop":
                assert action.stop_j is not None
                stopped = ("stop", 9 * elapsed + action.stop_j)
            else:
                assert action.live_root is not None
                root = canonical_offset_orbit(action.live_root)
        if elapsed + 1 in boundaries:
            results.append(stopped if stopped is not None else ("live", root))
    return tuple(results)


def _assert_completed_columns_without_point_replay(
    monkeypatch: pytest.MonkeyPatch,
    *,
    levels: int,
    roots: tuple[int, ...],
    phases: tuple[int, ...],
    check_b32: bool,
) -> None:
    view = production_semantic_owner()
    samples = tuple(
        (level, root, phase)
        for level in range(levels)
        for root in roots
        for phase in phases
    )
    expected = {
        (level, root, phase): result
        for root in roots
        for phase in phases
        for level, result in enumerate(_reference_levels(view, root, phase, levels))
    }

    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("symbolic square reopened point continuation")

    monkeypatch.setattr(SemanticContinuation, "evaluate_id", forbidden)
    monkeypatch.setattr(SemanticContinuation, "evaluate", forbidden)
    monkeypatch.setattr(SemanticFunctionArena, "__init__", forbidden)
    monkeypatch.setattr(return_scope_observer, "_legacy_rebase_result", forbidden)
    baseline_entries = view.ledger.entries
    baseline_nodes = view.ledger.nodes
    with SymbolicDecadePowers(view) as powers:
        powers.construct(0)
        monkeypatch.setattr(semantic_power, "canonical_return_template", forbidden)
        powers.construct(1)
        # B1 occurrence rebases are now settled. Higher powers must select
        # shifted right cofactors directly, without materializing translations.
        monkeypatch.setattr(semantic_power, "translate_return_columns", forbidden)
        # The bounded B32 decade regression stops at fiber 24, phase 42, Fork 5.
        if check_b32:
            assert powers.evaluate(5, 24, 42) == ("stop", 9 * 26 + 3)
        for sample in samples:
            assert powers.evaluate(*sample) == expected[sample]
        powers.construct(levels - 1)
        publications = view.ledger.counters["comma_power_publications"]
        substitution_states = view.ledger.counters["comma_power_substitution_states"]
        assert substitution_states > 0
        assert view.ledger.counters["comma_power_substitution_cofactors"] > 0
        assert "comma_power_column_joins" not in view.ledger.counters
        assert publications == 46 * levels
        column_id_hits = view.ledger.counters["comma_power_column_id_hits"]
        terminal_copies = view.ledger.counters["comma_power_absorbing_terminal_copies"]
        if check_b32:
            bindings: Mapping[object, object] = _memo(
                powers, "_powers"
            ).audit_payload_view()
            labels = tuple(
                label
                for root in range(46)
                for label in cast(_PowerBinding, bindings[5, root]).labels
            )
            assert labels
            assert all(label >= 46 for label in labels)
            b32_offsets = tuple(label - 46 for label in labels)
            assert max(offset // 9 for offset in b32_offsets) == 26
            assert column_id_hits > 0
            assert terminal_copies > 0
            assert powers.evaluate(5, 24, 42) == ("stop", 237)
        assert view.ledger.counters["comma_power_publications"] == publications
        assert (
            view.ledger.counters["comma_power_substitution_states"]
            == substitution_states
        )
        assert view.ledger.counters["comma_power_column_id_hits"] == column_id_hits
        assert (
            view.ledger.counters["comma_power_absorbing_terminal_copies"]
            == terminal_copies
        )
    assert view.ledger.entries == baseline_entries
    assert view.ledger.nodes == baseline_nodes
    with pytest.raises(RuntimeError, match="closed"):
        powers.evaluate(0, 0, 0)


@pytest.mark.validation
def test_completed_columns_square_without_point_replay_on_small_powers(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    view = _synthetic_power_owner()
    baseline_entries = view.ledger.entries
    baseline_nodes = view.ledger.nodes

    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("symbolic square reopened point continuation")

    with SymbolicDecadePowers(view) as powers:
        powers.construct(0)
        assert powers.evaluate(0, 0, 0) == ("live", 1)
        assert powers.evaluate(0, 0, 1) == ("stop", 2)
        monkeypatch.setattr(SemanticContinuation, "evaluate_id", forbidden)
        monkeypatch.setattr(SemanticContinuation, "evaluate", forbidden)
        monkeypatch.setattr(SemanticFunctionArena, "__init__", forbidden)
        monkeypatch.setattr(return_scope_observer, "_legacy_rebase_result", forbidden)
        monkeypatch.setattr(semantic_power, "canonical_return_template", forbidden)
        powers.construct(1)
        monkeypatch.setattr(semantic_power, "translate_return_columns", forbidden)
        # Root 0 is live in the first decade and stops in the second. The
        # ordered stop at local phase 1 is therefore 9 + 6, not the immediate
        # phase-zero Stop 5 or root 0's phase-one Stop 2.
        assert powers.evaluate(1, 0, 0) == ("stop", 15)
        assert powers.evaluate(1, 0, 1) == ("stop", 2)
        assert powers.evaluate(0, 2, 923) == ("live", 1)
        # The +1 exponent crosses the clock wrap: root 2's phase-923 Live
        # action is followed by root 1's phase-zero Stop, giving 9 + 5.
        assert powers.evaluate(1, 2, 923) == ("stop", 14)
        assert powers.evaluate(1, 2, 922) == ("stop", 3)
        assert powers.evaluate(1, 0, 923) == ("stop", 2)
        assert powers.evaluate(1, 1, 0) == ("stop", 5)
        counters = view.ledger.counters
        assert counters["comma_power_substitution_states"] > 0
        assert counters["comma_power_substitution_cofactors"] > 0
        assert counters["comma_power_publications"] == 46 * 2
    assert view.ledger.entries == baseline_entries
    assert view.ledger.nodes == baseline_nodes
    with pytest.raises(RuntimeError, match="closed"):
        powers.evaluate(0, 0, 0)


@pytest.mark.validation
@pytest.mark.exhaustive
@pytest.mark.explicit_exhaustive
def test_completed_columns_square_without_point_replay(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    _assert_completed_columns_without_point_replay(
        monkeypatch,
        levels=6,
        roots=(0, 7, 24, 45),
        phases=(0, 1, 42, 460, 923),
        check_b32=True,
    )


def test_symbolic_power_requires_complete_ordered_root_authority() -> None:
    view = production_semantic_owner(())
    before = view.ledger.owner_count
    with pytest.raises(ValueError, match="46 ordered canonical roots"):
        SymbolicDecadePowers(view)
    assert view.ledger.owner_count == before


def test_symbolic_power_owner_name_collision_preflights_without_inventory(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    view = _synthetic_power_owner()
    ledger = view.ledger
    next_prefix = ledger.owner_count + 1
    owner = ledger.register(
        f"comma-symbolic-powers-{next_prefix}-columns", "semantic_return_column"
    )
    ledger.make_dict(owner)
    before = ledger.owner_count

    def forbidden_inventory(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("owner-name preflight must not inventory ledger stores")

    monkeypatch.setattr(ledger, "inventory", forbidden_inventory)
    with pytest.raises(ValueError, match="owner name is already registered"):
        SymbolicDecadePowers(view)
    assert ledger.owner_count == before


def test_failed_symbolic_power_close_is_fail_closed_and_retryable(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    view = _synthetic_power_owner()
    baseline_entries = view.ledger.entries
    baseline_nodes = view.ledger.nodes
    powers = SymbolicDecadePowers(view)
    owners = (
        _memo(powers, "_input_templates").owner,
        _memo(powers, "_powers").owner,
        _memo(powers, "_columns").owner,
        _memo(powers, "_base").owner,
        _workspace_owner(powers),
    )
    power_memo = _memo(powers, "_powers")
    dispose_powers = power_memo.dispose
    attempts = 0

    def fail_once() -> None:
        nonlocal attempts
        attempts += 1
        if attempts == 1:
            raise RuntimeError("power memo cleanup failed")
        dispose_powers()

    monkeypatch.setattr(power_memo, "dispose", fail_once)
    with pytest.raises(RuntimeError, match="power memo cleanup failed"):
        powers.close()

    assert attempts == 1
    assert _lifecycle_flag(powers, "_closing")
    assert not _lifecycle_flag(powers, "_closed")
    assert view.ledger.inventory_owner(owners[0]).disposed
    assert not view.ledger.inventory_owner(owners[1]).disposed
    assert all(view.ledger.inventory_owner(owner).disposed for owner in owners[2:])
    with pytest.raises(RuntimeError, match="closing or closed"):
        powers.construct(0)
    with pytest.raises(RuntimeError, match="closing or closed"):
        powers.__enter__()

    monkeypatch.undo()
    powers.close()
    assert _lifecycle_flag(powers, "_closed")
    assert not _lifecycle_flag(powers, "_closing")
    assert all(view.ledger.inventory_owner(owner).disposed for owner in owners)
    assert view.ledger.entries == baseline_entries
    assert view.ledger.nodes == baseline_nodes


def test_symbolic_power_context_disposes_its_workspace_on_failure() -> None:
    view = _synthetic_power_owner()
    owner: int | None = None
    with (
        pytest.raises(ValueError, match="synthetic consumer failure"),
        SymbolicDecadePowers(view) as powers,
    ):
        owner = _workspace_owner(powers)
        raise ValueError("synthetic consumer failure")
    assert owner is not None
    with pytest.raises(RuntimeError, match="disposed"):
        view.ledger.registered_container(owner)
    powers.close()
