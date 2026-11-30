"""The packed Antihydra contract must match Isabelle's exact export."""

from pathlib import Path

import pytest

from devtools.checks.antihydra_arithmetic_export import (
    ASSET,
    DIGEST,
    EXPORT,
    verify_arithmetic_native_export,
)


def test_native_contract_rejects_changed_or_ambiguous_payload(tmp_path: Path) -> None:
    source = Path(__file__).parents[2] / "src" / "number_compiler" / ASSET
    payload = source.read_bytes()
    packaged = tmp_path / "packaged.json"
    packaged.write_bytes(payload)
    export = tmp_path / "native" / EXPORT
    export.parent.mkdir()
    with pytest.raises(ValueError, match="expected one"):
        verify_arithmetic_native_export(export.parent, packaged)
    export.write_bytes(payload)
    assert verify_arithmetic_native_export(export.parent, packaged) == DIGEST
    duplicate = export.parent / "other" / EXPORT
    duplicate.parent.mkdir()
    duplicate.write_bytes(payload)
    with pytest.raises(ValueError, match="expected one"):
        verify_arithmetic_native_export(export.parent, packaged)
    duplicate.unlink()
    packaged.write_bytes(payload.replace(b'"source":8', b'"source":9'))
    with pytest.raises(ValueError, match="differs"):
        verify_arithmetic_native_export(export.parent, packaged)
    export.write_bytes(packaged.read_bytes())
    with pytest.raises(ValueError, match="registered export"):
        verify_arithmetic_native_export(export.parent, packaged)
