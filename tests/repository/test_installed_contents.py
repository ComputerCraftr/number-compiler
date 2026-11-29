"""Distribution inventory comes from source, including non-Python resources."""

import shutil
import subprocess
import sys
import sysconfig
from hashlib import sha256
from io import StringIO
from pathlib import Path
from zipfile import ZipFile

import pytest

from devtools.checks import installed_distribution
from devtools.checks.installed_distribution import validate_wheel_contents
from devtools.paths import repository_root
from number_compiler.sequences.comma import future_provider
from number_compiler.sequences.comma.future_artifact import (
    FUTURE_NATIVE_EXPORT,
    FUTURE_PROVIDER_ASSET,
    RETIRED_FUTURE_PROVIDER_ASSET,
)


@pytest.mark.parametrize("fault", ["extra", "missing", "stale", "proofs", "none"])
def test_wheel_rejects_obsolete_build_products(tmp_path: Path, fault: str) -> None:
    source = tmp_path / "src"
    package = source / "number_compiler"
    package.mkdir(parents=True)
    (package / "__init__.py").write_text("VALUE = 1\n")
    (package / "py.typed").write_text("")
    wheel = tmp_path / "package.whl"
    with ZipFile(wheel, "w") as archive:
        archive.writestr(
            "number_compiler/__init__.py",
            "VALUE = 2\n" if fault == "stale" else "VALUE = 1\n",
        )
        if fault != "missing":
            archive.writestr("number_compiler/py.typed", "")
        if fault == "proofs":
            archive.writestr(
                "proofs/isabelle/Test.thy", "theory Test imports Main begin end"
            )
        if fault == "extra":
            archive.writestr("number_compiler/obsolete.py", "")
    if fault == "none":
        assert len(validate_wheel_contents(wheel, source)) == 2
    else:
        with pytest.raises(ValueError):
            validate_wheel_contents(wheel, source)


def test_comma_wheel_rejects_duplicate_resource_even_if_last_copy_matches(
    tmp_path: Path,
) -> None:
    source = tmp_path / "src"
    resource = source / "number_compiler" / "kernels" / FUTURE_PROVIDER_ASSET
    resource.parent.mkdir(parents=True)
    resource.write_bytes(b"reviewed artifact")
    name = f"number_compiler/kernels/{FUTURE_PROVIDER_ASSET}"
    wheel = tmp_path / "package.whl"
    with ZipFile(wheel, "w") as archive:
        archive.writestr(name, b"different artifact")
        with pytest.warns(UserWarning, match="Duplicate name"):
            archive.writestr(name, b"reviewed artifact")
    with pytest.raises(ValueError, match="duplicate package files") as duplicate:
        validate_wheel_contents(wheel, source)
    assert name in str(duplicate.value)


@pytest.mark.parametrize(
    "shape", ["pure", "native", "unrequested", "missing", "wrong-abi", "source-leak"]
)
def test_wheel_native_reversal_has_one_opt_in_abi_member(
    tmp_path: Path, shape: str
) -> None:
    source = tmp_path / "src"
    kernels = source / "number_compiler" / "kernels"
    build_sources = kernels / "native_reverse"
    build_sources.mkdir(parents=True)
    (build_sources / "carry.cpp").write_text("int carry();\n")
    (build_sources / "carry.hpp").write_text("int carry();\n")
    (kernels / "__init__.py").write_text("")
    suffix = sysconfig.get_config_var("EXT_SUFFIX")
    native_name = f"number_compiler/kernels/_reverse_quotients{suffix}"
    (source / native_name).write_bytes(b"checkout build product")
    wheel = tmp_path / "package.whl"
    with ZipFile(wheel, "w") as archive:
        archive.writestr("number_compiler/kernels/__init__.py", "")
        if shape in {"native", "unrequested"}:
            archive.writestr(native_name, b"binary fixture")
        if shape == "wrong-abi":
            archive.writestr(f"{native_name}.wrong", b"wrong ABI")
        if shape == "source-leak":
            archive.writestr("number_compiler/kernels/native_reverse/carry.cpp", "")

    native_reverse = shape in {"native", "missing", "wrong-abi"}
    if shape in {"pure", "native"}:
        members = validate_wheel_contents(
            wheel, source, extensions=("_reverse_quotients",) if native_reverse else ()
        )
        assert (native_name in members) is native_reverse
    else:
        with pytest.raises(ValueError, match=r"(extra|missing)_package_files"):
            validate_wheel_contents(
                wheel,
                source,
                extensions=("_reverse_quotients",) if native_reverse else (),
            )


def test_cf_build_flag_requests_its_abi(monkeypatch: pytest.MonkeyPatch) -> None:
    import sys

    monkeypatch.setattr(sys, "platform", "linux")
    for flag in (
        "NUMBER_COMPILER_BUILD_CF_CONTINUANT",
        "NUMBER_COMPILER_BUILD_NATIVE_REVERSE",
        "NUMBER_COMPILER_BUILD_REFLECTED_MULTIPLY",
        "NUMBER_COMPILER_BUILD_COLLATZ_CARRY",
    ):
        monkeypatch.delenv(flag, raising=False)
    assert installed_distribution.requested_extensions() == ()
    monkeypatch.setenv("NUMBER_COMPILER_BUILD_CF_CONTINUANT", "1")
    assert installed_distribution.requested_extensions() == ("_cf_continuant",)
    monkeypatch.setenv("NUMBER_COMPILER_BUILD_NATIVE_REVERSE", "1")
    assert installed_distribution.requested_extensions() == (
        "_reverse_quotients",
        "_cf_continuant",
    )
    monkeypatch.setenv("NUMBER_COMPILER_BUILD_COLLATZ_CARRY", "1")
    assert installed_distribution.requested_extensions()[-1] == "_collatz_carry"


def test_mac_arm64_default_wheel_and_pure_override(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    import sys
    import sysconfig

    from number_compiler.kernels._native_build import EXTENSION_FLAGS

    for flag in EXTENSION_FLAGS.values():
        monkeypatch.delenv(flag, raising=False)
    monkeypatch.setattr(sys, "platform", "darwin")
    monkeypatch.setattr(sysconfig, "get_platform", lambda: "macosx-14.0-arm64")
    assert installed_distribution.requested_extensions() == (
        "_reverse_quotients",
        "_reflected_multiply",
        "_cf_continuant",
    )
    monkeypatch.setattr(sysconfig, "get_platform", lambda: "macosx-14.0-universal2")
    assert installed_distribution.requested_extensions() == ()
    monkeypatch.setattr(sysconfig, "get_platform", lambda: "macosx-14.0-arm64")
    monkeypatch.setenv("NUMBER_COMPILER_BUILD_NATIVE_REVERSE", "0")
    monkeypatch.setenv("NUMBER_COMPILER_BUILD_REFLECTED_MULTIPLY", "0")
    monkeypatch.setenv("NUMBER_COMPILER_BUILD_CF_CONTINUANT", "0")
    assert installed_distribution.requested_extensions() == ()


@pytest.mark.parametrize("leak", [False, True])
def test_cf_native_sources_are_excluded_from_wheel(tmp_path: Path, leak: bool) -> None:
    source = tmp_path / "src"
    native = source / "number_compiler" / "kernels" / "native_cf"
    native.mkdir(parents=True)
    (native / "continuant.cpp").write_text("int cf();\n")
    wheel = tmp_path / "package.whl"
    with ZipFile(wheel, "w") as archive:
        if leak:
            archive.writestr("number_compiler/kernels/native_cf/continuant.cpp", "")
    if leak:
        with pytest.raises(ValueError, match="extra_package_files"):
            validate_wheel_contents(wheel, source)
    else:
        assert validate_wheel_contents(wheel, source) == []


def test_combined_wheel_requires_each_selected_kernel(tmp_path: Path) -> None:
    source = tmp_path / "src"
    package = source / "number_compiler" / "kernels"
    package.mkdir(parents=True)
    modules = (
        "_reverse_quotients",
        "_reflected_multiply",
        "_cf_continuant",
        "_collatz_carry",
    )
    wheel = tmp_path / "combined.whl"
    with ZipFile(wheel, "w") as output:
        for name in modules:
            output.writestr(
                f"number_compiler/kernels/{name}{sysconfig.get_config_var('EXT_SUFFIX')}",
                b"extension",
            )
    assert len(validate_wheel_contents(wheel, source, extensions=modules)) == len(
        modules
    )
    for omitted in modules:
        with pytest.raises(ValueError, match="extra_package_files"):
            validate_wheel_contents(
                wheel,
                source,
                extensions=tuple(module for module in modules if module != omitted),
            )


def test_wheel_verification_keeps_flushed_last_stage_on_failure(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    wheel = tmp_path / "package.whl"
    wheel.touch()

    class FlushTrackingStderr(StringIO):
        flush_count = 0

        def flush(self) -> None:
            self.flush_count += 1
            super().flush()

    stderr = FlushTrackingStderr()

    def reject_contents(
        _wheel: Path, _source: Path, *, extensions: tuple[str, ...] = ()
    ) -> list[str]:
        assert not extensions
        raise ValueError("controlled content-validation failure")

    monkeypatch.setattr(sys, "stderr", stderr)
    monkeypatch.setattr(
        installed_distribution, "validate_wheel_contents", reject_contents
    )

    with pytest.raises(ValueError, match="controlled content-validation failure"):
        installed_distribution.verify_wheel(wheel)

    assert stderr.getvalue() == "package-stage: wheel-content-validation:start\n"
    assert stderr.flush_count == 1


@pytest.mark.parametrize("fault", ("missing", "duplicate", "stale", "identical"))
def test_comma_release_binds_packaged_bytes_to_the_native_export(
    tmp_path: Path, fault: str
) -> None:
    export = tmp_path / "export"
    export.mkdir()
    asset = tmp_path / installed_distribution.COMMA_RELEASE_ASSET
    from number_compiler.sequences.comma.future_codec_common import (
        FUTURE_SOURCE_UNIVERSE,
        canonical_json_bytes,
    )
    from number_compiler.sequences.comma.future_live_graph import (
        LIVE_GRAPH_AUTHORITY,
        LIVE_GRAPH_FORMAT,
    )

    payload = canonical_json_bytes(
        {
            "format": LIVE_GRAPH_FORMAT,
            "authority": LIVE_GRAPH_AUTHORITY,
            "state_universe": FUTURE_SOURCE_UNIVERSE,
            "source_radices": [3, 4, 7, 11],
            "source_roots": [0] * 16,
            "source_nodes": [[0]],
            "controls": [["landmine", None]],
            "ordered_children": [[None, None]],
            "live_classes": [False],
        }
    )
    asset.write_bytes(b"stale wheel data" if fault == "stale" else payload)
    if fault != "missing":
        (export / installed_distribution.COMMA_NATIVE_EXPORT).write_bytes(payload)
    if fault == "duplicate":
        other = export / "second-theory"
        other.mkdir()
        (other / installed_distribution.COMMA_NATIVE_EXPORT).write_bytes(payload)
    if fault == "identical":
        assert (
            installed_distribution.verify_comma_native_export(export, asset)
            == sha256(payload).hexdigest()
        )
    else:
        with pytest.raises(ValueError, match="native (build|export)"):
            installed_distribution.verify_comma_native_export(export, asset)


def test_comma_native_export_diagnostics_identify_missing_or_changed_files(
    tmp_path: Path,
) -> None:
    export = tmp_path / "export"
    export.mkdir()
    asset = tmp_path / "wheel-resource.json"
    native = export / installed_distribution.COMMA_NATIVE_EXPORT

    with pytest.raises(ValueError, match="native build") as missing:
        installed_distribution.verify_comma_native_export(export, asset)
    assert str(export) in str(missing.value)
    assert installed_distribution.COMMA_NATIVE_EXPORT in str(missing.value)

    native.write_bytes(b"native")
    with pytest.raises(ValueError, match="missing.*native export") as missing_asset:
        installed_distribution.verify_comma_native_export(export, asset)
    assert str(asset) in str(missing_asset.value)
    assert str(native) in str(missing_asset.value)

    asset.write_bytes(b"stale")
    with pytest.raises(ValueError, match="differs from the native export") as stale:
        installed_distribution.verify_comma_native_export(export, asset)
    assert sha256(b"native").hexdigest() in str(stale.value)
    assert sha256(b"stale").hexdigest() in str(stale.value)

    duplicate = export / "other" / installed_distribution.COMMA_NATIVE_EXPORT
    duplicate.parent.mkdir()
    duplicate.write_bytes(b"native")
    with pytest.raises(ValueError, match="native build") as multiple:
        installed_distribution.verify_comma_native_export(export, asset)
    assert str(native) in str(multiple.value)
    assert str(duplicate) in str(multiple.value)


def test_comma_native_export_rejects_identical_non_v4_bytes(tmp_path: Path) -> None:
    export = tmp_path / "export"
    export.mkdir()
    payload = b'{"artifact":"native fixture"}\n'
    (export / installed_distribution.COMMA_NATIVE_EXPORT).write_bytes(payload)
    asset = tmp_path / installed_distribution.COMMA_RELEASE_ASSET
    asset.write_bytes(payload)
    with pytest.raises(ValueError, match="rank-free graph schema"):
        installed_distribution.verify_comma_native_export(export, asset)


def test_comma_release_filename_is_shared_by_runtime_and_native_checks() -> None:
    assert future_provider.FUTURE_PROVIDER_ASSET == FUTURE_PROVIDER_ASSET
    assert installed_distribution.COMMA_RELEASE_ASSET == FUTURE_PROVIDER_ASSET
    assert installed_distribution.COMMA_NATIVE_EXPORT == FUTURE_NATIVE_EXPORT
    assert FUTURE_PROVIDER_ASSET != RETIRED_FUTURE_PROVIDER_ASSET


def test_comma_installed_reference_cases_use_pinned_oeis_data(tmp_path: Path) -> None:
    cases = installed_distribution.comma_installed_reference_cases(repository_root())
    assert cases[0] == (1, 20)
    assert tuple(index for index, _ in cases) == (1, 2, 5, 100, 20000)
    assert cases[-1] == (20000, 1039404)

    fixture = tmp_path / "tests/support/oeis/b367620.txt"
    fixture.parent.mkdir(parents=True)
    fixture.write_text("1 20\n", encoding="ascii")
    with pytest.raises(ValueError, match="checksum mismatch"):
        installed_distribution.comma_installed_reference_cases(tmp_path)


def test_wheel_packages_the_reviewed_comma_name_from_project_metadata(
    tmp_path: Path,
) -> None:
    """Exercise setuptools with both candidate names and inspect its wheel."""
    source = repository_root()
    stage = tmp_path / "source"
    stage.mkdir()
    for name in ("pyproject.toml", "README.md", "LICENSE"):
        shutil.copy2(source / name, stage / name)
    package = stage / "src" / "number_compiler"
    kernels = package / "kernels"
    kernels.mkdir(parents=True)
    (package / "__init__.py").write_text("", encoding="utf-8")
    (package / "py.typed").write_text("", encoding="utf-8")
    expected = b'{"untrusted":true}\n'
    (kernels / FUTURE_PROVIDER_ASSET).write_bytes(expected)
    retired = (
        RETIRED_FUTURE_PROVIDER_ASSET,
        "physical_collatz_four.zlib",
        "physical_collatz_eight_left.zlib",
        "comma_prefix_v1.jsonl.gz",
    )
    for name in retired:
        (kernels / name).write_bytes(b"retired")
    wheels = tmp_path / "wheels"
    subprocess.run(
        (
            sys.executable,
            "-m",
            "pip",
            "wheel",
            "--no-index",
            "--no-deps",
            "--no-build-isolation",
            "--wheel-dir",
            str(wheels),
            str(stage),
        ),
        check=True,
        capture_output=True,
        text=True,
        timeout=45,
    )
    (built,) = wheels.glob("*.whl")
    with ZipFile(built) as archive:
        assert (
            archive.read(f"number_compiler/kernels/{FUTURE_PROVIDER_ASSET}") == expected
        )
        assert not {f"number_compiler/kernels/{name}" for name in retired}.intersection(
            archive.namelist()
        )
