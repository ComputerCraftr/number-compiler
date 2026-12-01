"""Check the exact packaged Fermat source receipts against Isabelle exports."""

from __future__ import annotations

from collections.abc import Callable
from functools import partial
from pathlib import Path

from devtools.checks.native_proof_exports import NativeProofExport, exact_native_payload


def _verify_receipt(
    decode: Callable[[bytes], object],
    export_name: str,
    label: str,
    export_root: Path,
    packaged_asset: Path,
) -> str:
    payload, digest = exact_native_payload(
        export_root, packaged_asset, export_name, label
    )
    decode(payload)
    return digest


def fermat_four_native_export() -> NativeProofExport:
    from number_compiler.sequences.power_numbers.fermat_order_witness import (
        FERMAT_FOUR_ANCHOR_ASSET,
        FERMAT_FOUR_ANCHOR_SESSION,
        FERMAT_FOUR_ANCHOR_THEOREM,
        decode_fermat_four_anchor,
    )

    export_name = "fermat-four-source-anchor-v1.json"
    return NativeProofExport(
        "fermat-four",
        FERMAT_FOUR_ANCHOR_SESSION,
        FERMAT_FOUR_ANCHOR_THEOREM,
        export_name,
        FERMAT_FOUR_ANCHOR_ASSET,
        partial(
            _verify_receipt, decode_fermat_four_anchor, export_name, "Fermat anchor"
        ),
    )


def fermat_tripling_native_export() -> NativeProofExport:
    from number_compiler.sequences.power_numbers.fermat_tripling_source import (
        ROOT_RECEIPT_ASSET,
        ROOT_RECEIPT_EXPORT,
        ROOT_RECEIPT_SESSION,
        ROOT_RECEIPT_THEOREM,
        decode_tripling_roots,
    )

    return NativeProofExport(
        "fermat-tripling",
        ROOT_RECEIPT_SESSION,
        ROOT_RECEIPT_THEOREM,
        ROOT_RECEIPT_EXPORT,
        ROOT_RECEIPT_ASSET,
        partial(
            _verify_receipt,
            decode_tripling_roots,
            ROOT_RECEIPT_EXPORT,
            "Fermat tripling roots",
        ),
    )
