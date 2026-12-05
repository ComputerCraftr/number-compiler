"""Verify the native Antihydra arithmetic contract and its wheel resource."""

from __future__ import annotations

import json
from hashlib import sha256
from pathlib import Path

from devtools.checks.native_proof_exports import NativeProofExport, exact_native_payload
from number_compiler.arithmetic.contracts.input_validation import string_keyed_mapping

ASSET = "kernels/antihydra_arithmetic_v1.json"
EXPORT = "antihydra-arithmetic-v1.json"
DIGEST = "41b1dea2d4b7a4195b6b1c8bfa4f3e64d64959458552df0f923ee5d3b84f4d77"
EXPECTED = {
    "version": 1,
    "family": "antihydra",
    "source": 8,
    "ledger": 0,
    "step": "H+H//2",
    "excess_offset": 8,
    "centered_offset": 1,
    "index": "arithmetic",
}


def decode_arithmetic_contract(payload: bytes) -> dict[str, object]:
    """Require the registered export's exact bytes and interpretation."""
    if type(payload) is not bytes or sha256(payload).hexdigest() != DIGEST:
        raise ValueError("Antihydra arithmetic contract is not the registered export")
    try:
        parsed = string_keyed_mapping(json.loads(payload))
    except (ValueError, UnicodeDecodeError) as error:
        raise ValueError("Antihydra arithmetic contract is malformed") from error
    if parsed is None or parsed != EXPECTED:
        raise ValueError("Antihydra arithmetic contract has a different source")
    return dict(parsed)


def verify_arithmetic_native_export(export_root: Path, packaged_asset: Path) -> str:
    """Compare Isabelle's actual export to the packaged, pinned contract."""
    payload, digest = exact_native_payload(
        export_root, packaged_asset, EXPORT, "Antihydra arithmetic contract"
    )
    decode_arithmetic_contract(payload)
    return digest


def antihydra_arithmetic_native_export() -> NativeProofExport:
    return NativeProofExport(
        "antihydra-arithmetic",
        "Antihydra",
        "Antihydra_Arithmetic_Release.antihydra_arithmetic_release_contract",
        EXPORT,
        ASSET,
        verify_arithmetic_native_export,
    )
