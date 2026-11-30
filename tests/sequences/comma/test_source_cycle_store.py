"""Check admission and arithmetic independently of release registration."""

from __future__ import annotations

from collections.abc import Callable
from hashlib import sha256
from math import gcd
from types import MappingProxyType

import pytest

from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.comma import source_cycle_store
from number_compiler.sequences.comma.kernel_admission import (
    KERNEL_RELEASE_SCOPE,
    KernelInstanceAdmission,
)
from number_compiler.sequences.comma.source_descriptor_candidate import (
    _SOURCE20_SMALL_SECTORS,
)


def _ignore_charge(_: int) -> None:
    pass


def test_source_cycle_missing_approval_does_not_open_asset(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden(_: str) -> None:
        raise AssertionError("unregistered source cycle opened package data")

    monkeypatch.setattr(source_cycle_store, "_CYCLE_RELEASES", MappingProxyType({}))
    monkeypatch.setattr(source_cycle_store, "files", forbidden)
    with pytest.raises(PermissionError, match="no kernel-admitted"):
        source_cycle_store.load_registered_source_cycle(charge_work=_ignore_charge)


def test_source_cycle_rejects_foreign_theorem(monkeypatch: pytest.MonkeyPatch) -> None:
    digest = "0" * 64
    wrong = KernelInstanceAdmission(
        digest,
        source_cycle_store.SOURCE_CYCLE_SESSION,
        "Unrelated.TrueI",
        source_cycle_store.SOURCE_CYCLE_CONTRACT,
        source_cycle_store.SOURCE_CYCLE_CLAIMS,
        KERNEL_RELEASE_SCOPE,
    )
    monkeypatch.setattr(
        source_cycle_store, "_CYCLE_RELEASES", MappingProxyType({digest: wrong})
    )
    with pytest.raises(PermissionError, match="invalid native approval"):
        source_cycle_store.registered_source_cycle_release()


def test_source_cycle_checks_digest_before_parsing() -> None:
    with pytest.raises(PermissionError, match="digest differs"):
        source_cycle_store.decode_source_cycle_release(
            b"not JSON", "0" * 64, charge_work=_ignore_charge
        )
    payload = b'{"schema":"comma-source-cycle-release-v4"}\n'
    with pytest.raises(ValueError, match="release envelope"):
        source_cycle_store.decode_source_cycle_release(
            payload, sha256(payload).hexdigest(), charge_work=_ignore_charge
        )


def _prefix_record() -> dict[str, object]:
    rows: list[dict[str, object]] = []
    for source, duration, target in _SOURCE20_SMALL_SECTORS:
        leading = int(str(source)[0])
        width = 10 // gcd(leading, 10)
        current = source
        table: list[int] = []
        for _ in range(width):
            table.append(current - source)
            current += 10 * (current % 10) + leading
        rows.append(
            {
                "source": source,
                "duration": duration,
                "target": target,
                "leading": leading,
                "scale": len(str(source)) - 1,
                "cycle_length": width,
                "period": current - source,
                "displacements": table,
            }
        )
    return {
        "schema": "comma-source20-prefix-v1",
        "startup": [20, 22, 46, 107],
        "rows": rows,
    }


def test_prefix_decoder_uses_its_period_table_and_crossing() -> None:
    prefix = source_cycle_store._parse_prefix(_prefix_record())
    assert [
        prefix.cut(index, _ignore_charge, _ignore_charge)
        for index in (0, 3, 4, 5, 1939)
    ] == [20, 107, 178, 260, 100003]


def test_prefix_decoder_rejects_a_missing_crossing() -> None:
    prefix = _prefix_record()
    rows = prefix["rows"]
    assert isinstance(rows, list)
    rows[0]["target"] = 261
    with pytest.raises(ValueError, match="different checked crossing"):
        source_cycle_store._parse_prefix(prefix)


def test_source_cycle_reentrant_load_does_not_retain_nodes(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    ledger = ResourceLedger()
    store = source_cycle_store.SourceCycleStore(ledger)

    def interrupted(
        *, charge_work: Callable[[int], None]
    ) -> source_cycle_store.SourceCycleRelease:
        charge_work(1)
        raise PermissionError("fixture stopped before retaining data")

    def reenter(_: int) -> None:
        with pytest.raises(RuntimeError, match="reentrant source-cycle admission"):
            store.load_registered(charge_work=_ignore_charge)

    monkeypatch.setattr(source_cycle_store, "load_registered_source_cycle", interrupted)
    with pytest.raises(PermissionError, match="fixture stopped"):
        store.load_registered(charge_work=reenter)
    assert ledger.nodes == ledger.entries == 0
    store.close()
    with pytest.raises(RuntimeError, match="source-cycle store is closed"):
        store.load_registered(charge_work=_ignore_charge)
