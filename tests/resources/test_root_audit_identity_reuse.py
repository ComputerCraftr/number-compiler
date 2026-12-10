"""Root-audit caching fails closed under ordinary mutable replacement."""

from gc import collect
from weakref import ref

from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.ownership import audit_execution_ownership
from number_compiler.resources.stores import LedgerList


class _Root:
    def __init__(self, field: object) -> None:
        self.field = field


def test_replaced_tuple_cannot_reuse_stale_clean_ownership_audit() -> None:
    root = _Root(tuple([7]))
    ledger = ResourceLedger()
    ledger.register_execution_root(root)
    initial = audit_execution_ownership(ledger, fresh=False)
    assert initial.unregistered_containers == 0
    old_identity = id(root.field)
    root.field = None
    candidate: tuple[object, ...]
    for _ in range(10000):
        candidate = tuple([[]])
        if id(candidate) == old_identity:
            break
        del candidate
    # The correctness assertion must also hold on interpreters that choose
    # not to recycle this particular tuple allocation in the bounded search.
    else:
        candidate = tuple([[]])
    root.field = candidate
    current = audit_execution_ownership(ledger, fresh=False)
    fresh = audit_execution_ownership(ledger, fresh=True)
    assert current.unregistered_containers == fresh.unregistered_containers == 1


def test_untracked_nested_mutation_requires_a_fresh_audit() -> None:
    nested: list[object] = []
    root = _Root((nested,))
    ledger = ResourceLedger()
    ledger.register_execution_root(root)
    initial = audit_execution_ownership(ledger, fresh=False)
    assert initial.unregistered_containers == 1
    nested.append({})
    current = audit_execution_ownership(ledger, fresh=False)
    fresh = audit_execution_ownership(ledger, fresh=True)
    assert current.unregistered_containers == fresh.unregistered_containers == 2


def test_registered_store_still_reuses_audit_and_tracks_mutation() -> None:
    ledger = ResourceLedger()
    owner = ledger.register("tracked-root", "query_memo")
    store: LedgerList[object] = ledger.make_list(owner)
    root = _Root(store)
    ledger.register_execution_root(root)
    initial = audit_execution_ownership(ledger, fresh=False)
    assert audit_execution_ownership(ledger, fresh=False) is initial
    ledger.reserve(owner, entries=1, nodes=1)
    store.append(1)
    changed = audit_execution_ownership(ledger, fresh=False)
    assert changed is not initial
    assert audit_execution_ownership(ledger, fresh=False) is changed


def test_ordinary_registered_container_does_not_bypass_mutation_detection() -> None:
    ledger = ResourceLedger()
    owner = ledger.register("ordinary-store", "query_memo")
    store: list[object] = []
    ledger.register_container(owner, store, payloads=lambda: store)
    root = _Root(store)
    ledger.register_execution_root(root)
    initial = audit_execution_ownership(ledger, fresh=False)
    store.append({})
    changed = audit_execution_ownership(ledger, fresh=False)
    assert changed is not initial
    assert changed.unregistered_containers > initial.unregistered_containers


def test_cache_does_not_keep_a_root_alive_through_a_mutable_child() -> None:
    ledger = ResourceLedger()
    root = _Root(None)
    root.field = [root]
    ledger.register_execution_root(root)
    audit_execution_ownership(ledger, fresh=False)
    weak_root = ref(root)
    del root
    collect()
    assert weak_root() is None
    assert tuple(ledger.iter_execution_roots()) == ()


def test_weak_owner_identity_reuses_audit_without_retaining_owner() -> None:
    class Owner:
        def __eq__(self, other: object) -> bool:
            return True

    ledger = ResourceLedger()
    owner = Owner()
    root = _Root(owner)
    ledger.register_execution_root(root)
    first = audit_execution_ownership(ledger, fresh=False)
    assert audit_execution_ownership(ledger, fresh=False) is first
    weak_owner = ref(owner)
    root.field = Owner()
    del owner
    collect()
    assert weak_owner() is None
    assert audit_execution_ownership(ledger, fresh=False) is not first


def test_frozen_record_signature_detects_nested_low_level_mutation() -> None:
    from dataclasses import dataclass

    @dataclass(frozen=True, slots=True)
    class Record:
        value: int

    record = Record(1)
    root = _Root(record)
    ledger = ResourceLedger()
    ledger.register_execution_root(root)
    first = audit_execution_ownership(ledger, fresh=False)
    assert audit_execution_ownership(ledger, fresh=False) is first
    object.__setattr__(record, "value", 2)
    assert audit_execution_ownership(ledger, fresh=False) is not first
