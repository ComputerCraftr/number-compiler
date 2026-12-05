"""Native source checks reuse only the verified wheel of their acceptance run."""

from __future__ import annotations

import hashlib
import sysconfig
import zipfile
from contextlib import AbstractContextManager
from pathlib import Path

import pytest

from devtools.checks import acceptance_native as native_stage
from devtools.checks.acceptance_native import staged_native_wheel
from devtools.runs import EvidenceRun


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
    calls: list[str] = []

    def fail(*_args: object, **_kwargs: object) -> bool:
        calls.append("failed")
        return False

    with native_stage.acceptance_native(run, fail, enabled=False) as ready:
        assert ready
    assert not calls
    with native_stage.acceptance_native(run, fail, enabled=True) as ready:
        assert not ready
    assert calls == ["failed"]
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
