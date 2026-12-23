"""Distribution inventory comes from source, including non-Python resources."""

import shutil
import subprocess
import sys
import sysconfig
from collections.abc import Callable
from hashlib import sha256
from io import BytesIO, StringIO
from pathlib import Path
from zipfile import ZipFile

import pytest

from devtools.checks import installed_distribution
from devtools.checks.comma_source_cycle_index import SOURCE_CYCLE_NATIVE_EXPORT
from devtools.checks.fermat_source_exports import (
    fermat_four_native_export,
    fermat_tripling_native_export,
)
from devtools.checks.installed_distribution import validate_wheel_contents
from devtools.checks.native_proof_exports import NativeProofExport, exact_native_payload
from devtools.paths import repository_root


def fixture_wheel_bytes(members: dict[str, bytes]) -> bytes:
    """Build an in-memory wheel fixture for evidence validation tests."""
    buffer = BytesIO()
    with ZipFile(buffer, "w") as archive:
        for name, payload in members.items():
            archive.writestr(name, payload)
    return buffer.getvalue()


def write_installed_fixture(wheel: Path, site: Path, members: dict[str, bytes]) -> None:
    """Write a wheel and its matching isolated installation for verifier tests."""
    with ZipFile(wheel, "w") as archive:
        for name, data in members.items():
            archive.writestr(name, data)
            path = site / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)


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
    resource = (
        source
        / "number_compiler"
        / "kernels"
        / installed_distribution.SOURCE_CYCLE_RELEASE_ASSET
    )
    resource.parent.mkdir(parents=True)
    resource.write_bytes(b"reviewed artifact")
    name = (
        f"number_compiler/kernels/{installed_distribution.SOURCE_CYCLE_RELEASE_ASSET}"
    )
    wheel = tmp_path / "package.whl"
    with ZipFile(wheel, "w") as archive:
        archive.writestr(name, b"different artifact")
        with pytest.warns(UserWarning, match="Duplicate name"):
            archive.writestr(name, b"reviewed artifact")
    with pytest.raises(ValueError, match="duplicate package files") as duplicate:
        validate_wheel_contents(wheel, source)
    assert name in str(duplicate.value)


def test_foreign_linux_wheel_uses_explicit_checked_extension_suffix(
    tmp_path: Path,
) -> None:
    source = tmp_path / "src"
    kernels = source / "number_compiler" / "kernels"
    kernels.mkdir(parents=True)
    (kernels / "__init__.py").write_text("")
    suffix = ".cpython-312-aarch64-linux-gnu.so"
    native_name = f"number_compiler/kernels/_reverse_quotients{suffix}"
    wheel = tmp_path / "package.whl"
    with ZipFile(wheel, "w") as archive:
        archive.writestr("number_compiler/kernels/__init__.py", "")
        archive.writestr(native_name, b"binary")
    assert native_name in validate_wheel_contents(
        wheel, source, extensions=("_reverse_quotients",), extension_suffix=suffix
    )
    with pytest.raises(ValueError, match="invalid explicit extension suffix"):
        validate_wheel_contents(
            wheel,
            source,
            extensions=("_reverse_quotients",),
            extension_suffix="/bad.so",
        )


def test_foreign_linux_wheel_rejects_one_missing_native_extension(
    tmp_path: Path,
) -> None:
    from number_compiler.kernels._native_build import EXTENSION_FLAGS

    source = tmp_path / "src"
    kernels = source / "number_compiler" / "kernels"
    kernels.mkdir(parents=True)
    (kernels / "__init__.py").write_text("")
    suffix = ".cpython-312-aarch64-linux-gnu.so"
    names = tuple(EXTENSION_FLAGS)
    assert len(names) == 7
    wheel = tmp_path / "package.whl"
    with ZipFile(wheel, "w") as archive:
        archive.writestr("number_compiler/kernels/__init__.py", "")
        for name in names[:-1]:
            archive.writestr(f"number_compiler/kernels/{name}{suffix}", b"binary")
    with pytest.raises(ValueError, match="missing_package_files"):
        validate_wheel_contents(
            wheel, source, extensions=names, extension_suffix=suffix
        )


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
        "NUMBER_COMPILER_BUILD_NATIVE_POWER_QUOTIENT",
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
        "_power_quotient_tile",
    )
    monkeypatch.setattr(sysconfig, "get_platform", lambda: "macosx-14.0-universal2")
    assert installed_distribution.requested_extensions() == ()
    monkeypatch.setattr(sysconfig, "get_platform", lambda: "macosx-14.0-arm64")
    monkeypatch.setenv("NUMBER_COMPILER_BUILD_NATIVE_REVERSE", "0")
    monkeypatch.setenv("NUMBER_COMPILER_BUILD_REFLECTED_MULTIPLY", "0")
    monkeypatch.setenv("NUMBER_COMPILER_BUILD_CF_CONTINUANT", "0")
    monkeypatch.setenv("NUMBER_COMPILER_BUILD_NATIVE_POWER_QUOTIENT", "0")
    assert installed_distribution.requested_extensions() == ()


@pytest.mark.parametrize("leak", [False, True])
@pytest.mark.parametrize(
    ("directory", "filename"),
    [
        ("native_cf", "continuant.cpp"),
        ("native_common", "hash_mix.hpp"),
        ("native_prime", "prime_init.c"),
        ("native_common", "module_init.h"),
        ("native_comma", "comma_decimal_init.c"),
    ],
)
def test_native_build_sources_are_excluded_from_wheel(
    tmp_path: Path, leak: bool, directory: str, filename: str
) -> None:
    source = tmp_path / "src"
    native = source / "number_compiler" / "kernels" / directory
    native.mkdir(parents=True)
    (native / filename).write_text("// native build fixture\n")
    wheel = tmp_path / "package.whl"
    with ZipFile(wheel, "w") as archive:
        if leak:
            archive.writestr(f"number_compiler/kernels/{directory}/{filename}", "")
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
def test_source_cycle_binds_packaged_bytes_to_native_export(
    tmp_path: Path, fault: str
) -> None:
    export = tmp_path / "export"
    export.mkdir()
    asset = tmp_path / installed_distribution.SOURCE_CYCLE_RELEASE_ASSET
    payload = b"checked native bytes"
    asset.write_bytes(b"stale wheel data" if fault == "stale" else payload)
    export_path = Path("comma/source-cycle-v4.json")
    if fault != "missing":
        native = export / export_path
        native.parent.mkdir(parents=True)
        native.write_bytes(payload)
    if fault == "duplicate":
        other = export / "second-theory" / export_path
        other.parent.mkdir(parents=True)
        other.write_bytes(payload)
    if fault == "identical":
        data, digest = exact_native_payload(
            export,
            asset,
            SOURCE_CYCLE_NATIVE_EXPORT,
            "comma artifact",
        )
        assert data == payload
        assert digest == sha256(payload).hexdigest()
    else:
        with pytest.raises(ValueError, match="native (build|export)"):
            exact_native_payload(
                export,
                asset,
                SOURCE_CYCLE_NATIVE_EXPORT,
                "comma artifact",
            )


@pytest.mark.parametrize(
    "receipt_factory", [fermat_four_native_export, fermat_tripling_native_export]
)
def test_fermat_source_export_rejects_equal_but_unregistered_bytes(
    tmp_path: Path,
    receipt_factory: Callable[[], NativeProofExport],
) -> None:
    anchor = receipt_factory()
    source = repository_root() / "src" / "number_compiler" / anchor.package_path
    payload = source.read_bytes()
    export = tmp_path / "native"
    export.mkdir()
    native = export / anchor.export_name
    packaged = tmp_path / "packaged.json"
    native.write_bytes(payload)
    packaged.write_bytes(payload)
    assert anchor.verify(export, packaged) == sha256(payload).hexdigest()

    changed = payload.rstrip(b"\n") + b" "
    native.write_bytes(changed)
    packaged.write_bytes(changed)
    with pytest.raises(ValueError):
        anchor.verify(export, packaged)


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
    """Exercise setuptools with the native export and its navigation asset."""
    from number_compiler.sequences.comma.source_cycle_index import INDEX_ASSET
    from number_compiler.sequences.comma.source_cycle_store import SOURCE_CYCLE_ASSET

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
    (kernels / installed_distribution.SOURCE_CYCLE_RELEASE_ASSET).write_bytes(expected)
    (package / INDEX_ASSET).write_bytes(b"navigation index")
    retired = (
        "comma_semantic_future_v3.json",
        "comma_semantic_future_v4.json",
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
        assert archive.read(f"number_compiler/{SOURCE_CYCLE_ASSET}") == expected
        assert archive.read(f"number_compiler/{INDEX_ASSET}") == b"navigation index"
        assert not {f"number_compiler/kernels/{name}" for name in retired}.intersection(
            archive.namelist()
        )


@pytest.mark.parametrize("fault", ("none", "stale", "missing", "duplicate"))
def test_tested_wheel_requires_exact_checked_proof_bytes(
    tmp_path: Path, fault: str
) -> None:
    from number_compiler.sequences.comma.source_cycle_store import SOURCE_CYCLE_ASSET

    verified_bytes = b'{"checked":4}\n'
    manifest = {SOURCE_CYCLE_ASSET: sha256(verified_bytes).hexdigest()}
    member = f"number_compiler/{SOURCE_CYCLE_ASSET}"
    wheel = tmp_path / "tested.whl"
    with ZipFile(wheel, "w") as archive:
        if fault != "missing":
            content = b'{"checked":3}\n' if fault == "stale" else verified_bytes
            archive.writestr(member, content)
        if fault == "duplicate":
            with pytest.warns(UserWarning, match="Duplicate name"):
                archive.writestr(member, verified_bytes)
    for wheel_input in (wheel, wheel.read_bytes()):
        if fault == "none":
            installed_distribution.verify_wheel_proof_payloads(wheel_input, manifest)
        else:
            expected_error = (
                "proof bytes differ from the checked export"
                if fault == "stale"
                else "requires exactly one"
            )
            with pytest.raises(ValueError, match=expected_error):
                installed_distribution.verify_wheel_proof_payloads(
                    wheel_input, manifest
                )
