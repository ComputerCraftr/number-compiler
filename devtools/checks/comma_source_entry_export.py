"""Verify the installed scoped Entry receipt against its native Isabelle export."""

from __future__ import annotations

from pathlib import Path

from devtools.checks.native_proof_exports import NativeProofExport, exact_native_payload
from number_compiler.sequences.comma.source_cycle_store import (
    registered_source_cycle_release,
)
from number_compiler.sequences.comma.source_entry_receipt import (
    SOURCE_ENTRY_ASSET,
    SOURCE_ENTRY_EXPORT,
    SOURCE_ENTRY_SESSION,
    SOURCE_ENTRY_THEOREM,
    verify_source_entry_receipt,
)


def verify_entry_native_export(export_root: Path, packaged_asset: Path) -> str:
    """Require exact export bytes, checked against the registered v4 source."""
    payload, digest = exact_native_payload(
        export_root, packaged_asset, SOURCE_ENTRY_EXPORT, "Comma scoped Entry receipt"
    )
    source = registered_source_cycle_release()
    if source is None:
        raise PermissionError("no registered source-cycle release")
    verify_source_entry_receipt(payload, source.artifact_sha256)
    return digest


def comma_source_entry_native_export() -> NativeProofExport:
    return NativeProofExport(
        "comma-source-entry",
        SOURCE_ENTRY_SESSION,
        SOURCE_ENTRY_THEOREM,
        SOURCE_ENTRY_EXPORT,
        SOURCE_ENTRY_ASSET,
        verify_entry_native_export,
    )
