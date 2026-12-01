"""Fail-closed provenance before a source-cycle registration exists."""

from pathlib import Path

import pytest

from devtools.checks.comma_source_cycle_index import (
    SOURCE_CYCLE_NATIVE_EXPORT,
    verify_source_cycle_native_export,
)


def test_cycle_export_requires_one_native_copy_and_identical_package(
    tmp_path: Path,
) -> None:
    exports = tmp_path / "exports"
    exports.mkdir()
    packaged = tmp_path / "packaged.json"
    with pytest.raises(ValueError, match="native build"):
        verify_source_cycle_native_export(exports, packaged)
    native = exports / SOURCE_CYCLE_NATIVE_EXPORT
    native.parent.mkdir(parents=True)
    native.write_bytes(b"native bytes")
    with pytest.raises(ValueError, match="missing.*native export"):
        verify_source_cycle_native_export(exports, packaged)
    packaged.write_bytes(b"different")
    with pytest.raises(ValueError, match="differs from the native export"):
        verify_source_cycle_native_export(exports, packaged)
    duplicate = exports / "other" / SOURCE_CYCLE_NATIVE_EXPORT
    duplicate.parent.mkdir(parents=True)
    duplicate.write_bytes(b"native bytes")
    with pytest.raises(ValueError, match="native build"):
        verify_source_cycle_native_export(exports, packaged)
