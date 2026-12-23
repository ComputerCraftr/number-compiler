"""The native proof artifacts required by the complete release lane."""

from __future__ import annotations

from pathlib import Path

from devtools.checks.native_proof_exports import NativeProofExport, exact_native_payload


def verify_seed1_cut109(export_root: Path, packaged_asset: Path) -> str:
    """Require both byte equality and the runtime's registered digest."""
    from number_compiler.sequences.double_reverse.certified_rail_guard import (
        CUT109_SHA256,
        decode_export,
    )

    payload, digest = exact_native_payload(
        export_root, packaged_asset, "seed1-cut109-v1.json", "seed 1 cut 109"
    )
    decode_export(payload, CUT109_SHA256)
    return digest


def verify_seed196_rail(export_root: Path, packaged_asset: Path, cut: int) -> str:
    """Bind packaged rail bytes to the Isabelle export and runtime digest."""
    from number_compiler.sequences.double_reverse.certified_seed196_rail import (
        decode_export,
        registered_digest,
    )

    payload, digest = exact_native_payload(
        export_root, packaged_asset, f"seed196-cut{cut}-v1.json", f"seed 196 cut {cut}"
    )
    decode_export(payload, cut, registered_digest(cut))
    return digest


def verify_seed196_cut151(export_root: Path, packaged_asset: Path) -> str:
    return verify_seed196_rail(export_root, packaged_asset, 151)


def verify_seed196_cut152(export_root: Path, packaged_asset: Path) -> str:
    return verify_seed196_rail(export_root, packaged_asset, 152)


def family_release_exports() -> tuple[NativeProofExport, ...]:
    """Return the family source/physical proof exports."""
    from devtools.checks.antihydra_arithmetic_export import (
        antihydra_arithmetic_native_export,
    )
    from devtools.checks.antihydra_physical_export import (
        antihydra_physical_native_export,
    )
    from devtools.checks.fermat_source_exports import (
        fermat_four_native_export,
        fermat_tripling_native_export,
    )

    return (
        fermat_four_native_export(),
        fermat_tripling_native_export(),
        antihydra_arithmetic_native_export(),
        antihydra_physical_native_export(),
        NativeProofExport(
            "seed196-cut151",
            "Double_Reverse_Seed196_Export",
            "Double_Reverse_Seed196_Export.seed196_cut151_future",
            "seed196-cut151-v1.json",
            "kernels/double_reverse_seed196_cut151_v1.json",
            verify_seed196_cut151,
        ),
        NativeProofExport(
            "seed196-cut152",
            "Double_Reverse_Seed196_Export",
            "Double_Reverse_Seed196_Export.seed196_cut152_export_word",
            "seed196-cut152-v1.json",
            "kernels/double_reverse_seed196_cut152_v1.json",
            verify_seed196_cut152,
        ),
        NativeProofExport(
            "seed1-cut109",
            "Double_Reverse_Seed1_Readout",
            "Double_Reverse_Seed1_Readout.seed1_cut109_future",
            "seed1-cut109-v1.json",
            "kernels/double_reverse_seed1_cut109_v1.json",
            verify_seed1_cut109,
        ),
    )


def comma_source_exports() -> tuple[NativeProofExport, ...]:
    """Return the two exact Comma source exports."""
    from devtools.checks.comma_source_cycle_index import (
        SOURCE_CYCLE_NATIVE_EXPORT,
        verify_source_cycle_native_export,
    )
    from number_compiler.sequences.comma.source_cycle_store import (
        SOURCE_CYCLE_ASSET,
        SOURCE_CYCLE_SESSION,
        SOURCE_CYCLE_THEOREM,
    )

    return (
        NativeProofExport(
            "comma",
            SOURCE_CYCLE_SESSION,
            SOURCE_CYCLE_THEOREM,
            SOURCE_CYCLE_NATIVE_EXPORT,
            SOURCE_CYCLE_ASSET,
            verify_source_cycle_native_export,
        ),
        comma_entry_export(),
    )


def comma_entry_export() -> NativeProofExport:
    """Return the separately selectable source Entry receipt."""
    from devtools.checks.comma_source_entry_export import (
        comma_source_entry_native_export,
    )

    return comma_source_entry_native_export()


def release_exports() -> tuple[NativeProofExport, ...]:
    """Return all checked family and Comma source export authorities."""
    return (*family_release_exports(), *comma_source_exports())
