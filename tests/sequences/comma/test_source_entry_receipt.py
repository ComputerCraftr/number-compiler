"""Fail-closed scoped Entry receipt checks at the source lease boundary."""

from __future__ import annotations

import json
from pathlib import Path
from unittest.mock import patch

import pytest

from devtools.checks.comma_source_entry_export import verify_entry_native_export
from number_compiler.sequences.comma.cycle_entry_readout import ScaledEntryOffset
from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm
from number_compiler.sequences.comma.source_entry_receipt import (
    SOURCE_ENTRY_SHA256,
    issued_source_entry_receipt,
    verify_source_entry_receipt,
)
from tests.sequences.comma.support.entry_access import admitted_entry

SOURCE = "3729d457bd0e07952f1bee8d5366bb21bbcc33560b224f71f075445fac4722dc"


def _receipt() -> bytes:
    packet = {
        "schema": "comma-source-entry-v1",
        "source_cycle_sha256": SOURCE,
        "cycle_origin": ["N", 2, 10],
        "row": ["Z", 8, 1],
        "row_crossings": 9,
        "crossing": 4,
        "entry": ["Entry", 1, 0, 3],
        "exponent": 929,
        "cycle_decades": 924,
        "proof": {
            "session": "Comma_Source_Entry_Release",
            "theorem": "Comma_Source_Entry_Release.comma_source_entry_release_checked",
        },
    }
    return (json.dumps(packet, separators=(",", ":")) + "\n").encode("ascii")


def test_receipt_rejects_foreign_source_and_mutated_fields() -> None:
    payload = _receipt()
    verify_source_entry_receipt(payload, SOURCE)
    with pytest.raises(PermissionError, match="source or theorem"):
        verify_source_entry_receipt(payload, "0" * 64)
    for old, new in (
        (b'"crossing":4', b'"crossing":5'),
        (b'"exponent":929', b'"exponent":928'),
        (b'"cycle_decades":924', b'"cycle_decades":923'),
        (b'"Z",8,1', b'"N",8,1'),
        (b"comma_source_entry_release_checked", b"foreign_theorem"),
    ):
        assert old in payload
        with pytest.raises(PermissionError, match="native export"):
            verify_source_entry_receipt(payload.replace(old, new), SOURCE)
    with pytest.raises(PermissionError, match="resource bound"):
        verify_source_entry_receipt(payload + b" " * 4096, SOURCE)


def test_receipt_gates_direct_entry_cut_and_fails_closed(tmp_path: Path) -> None:
    owner = RankFreeCommaTerm(1, shared_cache=False)
    try:
        lease, charge_work, charge_bits = admitted_entry(owner)
        root = tmp_path / "root"
        asset = root / "kernels" / "comma_source_entry_v1.json"
        asset.parent.mkdir(parents=True)
        with patch(
            "number_compiler.sequences.comma.source_entry_receipt.files",
            return_value=root,
        ):
            with lease.checked_index() as source:
                assert not issued_source_entry_receipt(
                    source, charge_work=charge_work, charge_bits=charge_bits
                )
            assert "comma_source_entry_receipt_admissions" not in owner.ledger.counters
            asset.write_bytes(_receipt())
            with patch(
                "number_compiler.sequences.comma.source_entry_receipt._REGISTERED_SOURCE_ENTRY_RECEIPTS",
                frozenset[str](),
            ):
                with lease.checked_index() as source:
                    assert not issued_source_entry_receipt(
                        source, charge_work=charge_work, charge_bits=charge_bits
                    )
            with patch(
                "number_compiler.sequences.comma.source_entry_receipt._REGISTERED_SOURCE_ENTRY_RECEIPTS",
                frozenset({SOURCE_ENTRY_SHA256}),
            ):
                cut = lease.cycle_entry_cut(
                    2,
                    ScaledEntryOffset(3, 50, -7),
                    charge_work=charge_work,
                    charge_bits=charge_bits,
                )
            assert cut is not None and cut.base_clock is None
            assert owner.ledger.counters["comma_source_entry_receipt_admissions"] == 1
            assert owner.ledger.counters["comma_source_entry_receipt_read_bytes"] == 758
            assert owner.ledger.counters["comma_index_round_decodes"] == 1
            assert owner.ledger.counters["comma_work"] < 10_000
            asset.write_bytes(_receipt().replace(b'"crossing":4', b'"crossing":5'))
            with pytest.raises(PermissionError, match="native export"):
                lease.cycle_entry_cut(
                    3,
                    ScaledEntryOffset(3, 50, -7),
                    charge_work=charge_work,
                    charge_bits=charge_bits,
                )
    finally:
        owner.close()


def test_native_export_and_package_must_match(tmp_path: Path) -> None:
    native = tmp_path / "native" / "comma" / "source-entry-v1.json"
    native.parent.mkdir(parents=True)
    package = tmp_path / "package.json"
    native.write_bytes(_receipt())
    package.write_bytes(native.read_bytes())
    assert (
        verify_entry_native_export(tmp_path / "native", package) == SOURCE_ENTRY_SHA256
    )
    package.write_bytes(_receipt().replace(b'"exponent":929', b'"exponent":928'))
    with pytest.raises(ValueError, match="differs"):
        verify_entry_native_export(tmp_path / "native", package)


def test_live_scoped_entry_uses_checked_receipt_without_absolute_clock(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The physical Entry band is admitted independently of its absolute clock."""
    monkeypatch.delenv("NUMBER_COMPILER_ENABLE_COMMA_POWERED_INDEX", raising=False)
    with patch(
        "number_compiler.sequences.comma.source_clock_cache._fold",
        side_effect=AssertionError("Entry band acquired the absolute clock"),
    ):
        owner = RankFreeCommaTerm.from_cycle_entry(
            0, ScaledEntryOffset(0, 0, 23), shared_cache=False
        )
        assert owner is not None
        try:
            expected = 10**929 + 3 + 2 * 460 + 31 + 41 + 51
            assert owner.read_digit_band(0, 16) == tuple(
                map(int, str(expected)[-16:][::-1])
            )
            counters = owner.ledger.counters
            assert counters["comma_source_entry_receipt_admissions"] == 1
            assert counters.get("comma_index_round_decodes", 0) <= 1
            assert counters.get("comma_writer_completions", 0) == 0
        finally:
            owner.close()
