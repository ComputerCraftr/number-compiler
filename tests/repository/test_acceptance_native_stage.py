"""Native source checks reuse only the verified wheel of their acceptance run."""

from __future__ import annotations

import hashlib
import os
import subprocess
import sys
import sysconfig
import zipfile
from contextlib import AbstractContextManager
from pathlib import Path

import pytest

from devtools.checks import acceptance_native as native_stage
from devtools.checks import package_release
from devtools.checks.acceptance_native import staged_native_wheel
from devtools.runs import EvidenceRun
from number_compiler.kernels._native_build import EXTENSION_FLAGS


def _wheel_fixture(root: Path) -> tuple[Path, Path, str]:
    kernels = root / "src" / "number_compiler" / "kernels"
    kernels.mkdir(parents=True)
    (kernels / "__init__.py").write_text("# source\n")
    suffix = sysconfig.get_config_var("EXT_SUFFIX")
    assert isinstance(suffix, str) and suffix
    name = "_cf_continuant" + suffix
    wheel = root / "wheel.whl"
    with zipfile.ZipFile(wheel, "w") as archive:
        archive.writestr("number_compiler/kernels/__init__.py", "# source\n")
        archive.writestr("number_compiler/kernels/" + name, b"source-bound native")
    return wheel, kernels, name


def _stage(
    root: Path, wheel: Path, extensions: tuple[str, ...]
) -> AbstractContextManager[str]:
    digest = hashlib.sha256(wheel.read_bytes()).hexdigest()
    return staged_native_wheel(root, wheel, extensions, verified_sha256=digest)


def test_checked_native_wheel_is_staged_and_removed(tmp_path: Path) -> None:
    wheel, kernels, name = _wheel_fixture(tmp_path)
    with _stage(tmp_path, wheel, ("_cf_continuant",)) as digest:
        assert len(digest) == 64
        assert (kernels / name).read_bytes() == b"source-bound native"
    assert not (kernels / name).exists()


def test_native_stage_releases_files_after_interruption(tmp_path: Path) -> None:
    wheel, kernels, name = _wheel_fixture(tmp_path)
    with pytest.raises(RuntimeError, match="interrupted"):
        with _stage(tmp_path, wheel, ("_cf_continuant",)):
            raise RuntimeError("interrupted")
    assert not (kernels / name).exists()


def test_native_stage_refuses_changed_source_and_existing_binary(
    tmp_path: Path,
) -> None:
    wheel, kernels, name = _wheel_fixture(tmp_path)
    (kernels / "__init__.py").write_text("# changed\n")
    with pytest.raises(ValueError, match="stale package content"):
        with _stage(tmp_path, wheel, ("_cf_continuant",)):
            pass
    (kernels / "__init__.py").write_text("# source\n")
    (kernels / name).write_bytes(b"existing")
    with pytest.raises(ValueError, match="already contains"):
        with _stage(tmp_path, wheel, ("_cf_continuant",)):
            pass
    assert (kernels / name).read_bytes() == b"existing"


def test_native_stage_rejects_wrong_extensions_and_abi(tmp_path: Path) -> None:
    wheel, kernels, name = _wheel_fixture(tmp_path)
    for selection in ((), ("_cf_continuant", "_cf_continuant"), ("_foreign",)):
        with pytest.raises(ValueError):
            with _stage(tmp_path, wheel, selection):
                pass
    with pytest.raises(ValueError, match="missing_package_files"):
        with _stage(tmp_path, wheel, ("_reverse_quotients",)):
            pass
    assert not (kernels / name).exists()


def test_native_acceptance_never_stages_an_unverified_package(
    tmp_path: Path,
) -> None:
    run = EvidenceRun.__new__(EvidenceRun)
    run.path = tmp_path
    calls: list[tuple[str, tuple[str, ...], bool]] = []

    def fail(
        actual_run: EvidenceRun,
        name: str,
        command: tuple[str, ...],
        *,
        acceptance: bool,
    ) -> bool:
        assert actual_run is run
        calls.append((name, command, acceptance))
        return False

    with native_stage.acceptance_native(run, fail, enabled=False) as ready:
        assert ready
    assert not calls
    with native_stage.acceptance_native(run, fail, enabled=True) as ready:
        assert not ready
    assert calls == [
        (
            "package-native",
            (
                sys.executable,
                "-m",
                "devtools.checks.package_release",
                "--all-native-extensions",
                "--output-dir",
                str(tmp_path / "package-native"),
            ),
            True,
        )
    ]
    assert not (tmp_path / "package-native").exists()


def test_native_stage_rejects_changed_verified_wheel(tmp_path: Path) -> None:
    wheel, kernels, name = _wheel_fixture(tmp_path)
    digest = hashlib.sha256(wheel.read_bytes()).hexdigest()
    with zipfile.ZipFile(wheel, "a") as archive:
        archive.writestr("unexpected-member", b"tampered")
    with pytest.raises(ValueError, match="differs from its verification receipt"):
        with staged_native_wheel(
            tmp_path, wheel, ("_cf_continuant",), verified_sha256=digest
        ):
            pass
    assert not (kernels / name).exists()


def test_native_stage_preserves_replaced_binary_and_original(tmp_path: Path) -> None:
    wheel, kernels, name = _wheel_fixture(tmp_path)
    target = kernels / name
    displaced = kernels / "displaced-native"
    with pytest.raises(ValueError, match="extension was replaced"):
        with _stage(tmp_path, wheel, ("_cf_continuant",)):
            target.rename(displaced)
            target.write_bytes(b"foreign replacement")
    assert target.read_bytes() == b"foreign replacement"
    assert displaced.read_bytes() == b"source-bound native"


def test_native_stage_preserves_replaced_directory(tmp_path: Path) -> None:
    wheel, kernels, name = _wheel_fixture(tmp_path)
    displaced = kernels.with_name("displaced-kernels")
    with pytest.raises(ValueError, match="directory was replaced"):
        with _stage(tmp_path, wheel, ("_cf_continuant",)):
            kernels.rename(displaced)
            kernels.mkdir()
            (kernels / name).write_bytes(b"foreign replacement")
    assert (kernels / name).read_bytes() == b"foreign replacement"
    assert (displaced / name).read_bytes() == b"source-bound native"


@pytest.mark.parametrize("all_native", [False, True])
def test_package_release_selects_and_verifies_exact_extensions(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, all_native: bool
) -> None:
    root = tmp_path / "source"
    root.mkdir()
    for name in ("pyproject.toml", "setup.py", "MANIFEST.in", "README.md", "LICENSE"):
        (root / name).write_text(name, encoding="utf-8")
    (root / "src").mkdir()
    output = tmp_path / "output"
    output.mkdir()
    monkeypatch.setattr(package_release, "repository_root", lambda: root)

    def temporary_report(_name: str) -> Path:
        return output

    monkeypatch.setattr(package_release, "report_directory", temporary_report)
    monkeypatch.setattr(
        package_release, "requested_extensions", lambda: ("_cf_continuant",)
    )
    monkeypatch.setattr(
        sys,
        "argv",
        ["package_release", *(["--all-native-extensions"] if all_native else [])],
    )
    build_environments: list[dict[str, str] | None] = []
    admitted_extensions: list[tuple[str, ...]] = []

    def build(
        command: tuple[str, ...], *, check: bool, env: dict[str, str] | None
    ) -> None:
        assert command[:5] == (sys.executable, "-m", "pip", "wheel", "--no-deps")
        assert command[5:7] == ("--wheel-dir", str(output))
        assert check
        build_environments.append(env)
        (output / "package.whl").write_bytes(b"wheel")

    def verify(
        wheel: Path,
        *,
        extensions: tuple[str, ...],
        source_cycle_native_export: Path | None,
    ) -> dict[str, object]:
        assert wheel == output / "package.whl"
        assert source_cycle_native_export is None
        admitted_extensions.append(extensions)
        return {"wheel": wheel.name}

    monkeypatch.setattr(subprocess, "run", build)
    monkeypatch.setattr(package_release, "verify_wheel", verify)
    original = {flag: os.environ.get(flag) for flag in EXTENSION_FLAGS.values()}
    assert package_release.main() == 0
    assert {flag: os.environ.get(flag) for flag in EXTENSION_FLAGS.values()} == original
    if all_native:
        environment = build_environments[0]
        assert environment is not None
        assert all(environment[flag] == "1" for flag in EXTENSION_FLAGS.values())
        assert admitted_extensions == [tuple(EXTENSION_FLAGS)]
    else:
        assert build_environments == [None]
        assert admitted_extensions == [("_cf_continuant",)]
