"""Bind the packaged Antihydra finite physical certificate to its Isabelle export."""

from __future__ import annotations

from pathlib import Path

from devtools.checks.native_proof_exports import NativeProofExport, exact_native_payload
from number_compiler.sequences.antihydra.physical_certificate import (
    PHYSICAL_RESULT_ASSET,
    PHYSICAL_RESULT_SESSION,
    PHYSICAL_RESULT_THEOREM,
    decode_physical_contract,
)

EXPORT = "antihydra-physical-v1.json"


def verify_physical_native_export(export_root: Path, packaged_asset: Path) -> str:
    """Require the package and native proof export to contain identical bytes."""
    payload, digest = exact_native_payload(
        export_root, packaged_asset, EXPORT, "Antihydra physical result"
    )
    decode_physical_contract(payload)
    return digest


def antihydra_physical_native_export() -> NativeProofExport:
    return NativeProofExport(
        "antihydra-physical",
        PHYSICAL_RESULT_SESSION,
        PHYSICAL_RESULT_THEOREM,
        EXPORT,
        PHYSICAL_RESULT_ASSET,
        verify_physical_native_export,
    )
