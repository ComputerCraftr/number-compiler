"""Native source checks reuse only the verified wheel of their acceptance run."""

from __future__ import annotations

import hashlib
import json
import os
import shutil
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
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_dictionary,
    is_object_list,
)
from number_compiler.kernels._native_build import EXTENSION_FLAGS
from tests.support.git_repositories import commit_fixture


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
    from tests.support.private_attributes import set_private_test_attribute

    run = EvidenceRun.__new__(EvidenceRun)
    set_private_test_attribute(run, "_durable", None)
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


@pytest.mark.parametrize("mode", ("default", "native", "pure"))
def test_package_release_selects_and_verifies_exact_extensions(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, mode: str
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
    mode_flags = {
        "default": [],
        "native": ["--all-native-extensions"],
        "pure": ["--pure-python", "--retain-installation"],
    }
    monkeypatch.setattr(sys, "argv", ["package_release", *mode_flags[mode]])
    build_environments: list[dict[str, str] | None] = []
    admitted_extensions: list[tuple[str, ...]] = []

    def build(command: list[str], *, check: bool, env: dict[str, str] | None) -> None:
        assert tuple(command[:6]) == (
            sys.executable,
            "-B",
            "-m",
            "pip",
            "wheel",
            "--no-deps",
        )
        assert tuple(command[6:8]) == ("--wheel-dir", str(output))
        assert check
        build_environments.append(env)
        (output / "package.whl").write_bytes(b"wheel")

    def verify(
        wheel: Path,
        *,
        extensions: tuple[str, ...],
        source_cycle_native_export: Path | None,
        retained_installation: Path | None,
    ) -> dict[str, object]:
        assert wheel == output / "package.whl"
        assert source_cycle_native_export is None
        assert retained_installation == (
            output / "installed" if mode == "pure" else None
        )
        admitted_extensions.append(extensions)
        return {"wheel": wheel.name}

    monkeypatch.setattr(subprocess, "run", build)
    monkeypatch.setattr(package_release, "verify_wheel", verify)
    original = {flag: os.environ.get(flag) for flag in EXTENSION_FLAGS.values()}
    assert package_release.main() == 0
    assert {flag: os.environ.get(flag) for flag in EXTENSION_FLAGS.values()} == original
    (environment,) = build_environments
    assert environment is not None
    assert environment["SOURCE_DATE_EPOCH"] == "315532800"
    if sys.platform == "darwin":
        assert environment["LDFLAGS"].endswith("-Wl,-S")
    if mode == "default":
        assert {
            flag: environment.get(flag) for flag in EXTENSION_FLAGS.values()
        } == original
        assert admitted_extensions == [("_cf_continuant",)]
    else:
        expected = "1" if mode == "native" else "0"
        assert all(environment[flag] == expected for flag in EXTENSION_FLAGS.values())
        assert admitted_extensions == [
            tuple(EXTENSION_FLAGS) if mode == "native" else ()
        ]


@pytest.mark.parametrize("replacement", (None, "native", "pure"))
def test_paired_acceptance_owns_test_interpreters_and_rejects_replaced_wheels(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, replacement: str | None
) -> None:
    repository = tmp_path / "repo"
    kernels = repository / "src" / "number_compiler" / "kernels"
    kernels.mkdir(parents=True)
    (kernels / "__init__.py").write_text("# pinned source\n")
    (repository / ".gitignore").write_text("*.so\n*.pyd\n")
    commit_fixture(repository)
    suffix = sysconfig.get_config_var("EXT_SUFFIX")
    assert isinstance(suffix, str) and suffix
    vars_by_lane = {
        "native": "NUMBER_COMPILER_INSTALLED_PYTHON",
        "pure": "NUMBER_COMPILER_INSTALLED_PURE_PYTHON",
    }
    for setting in vars_by_lane.values():
        monkeypatch.setenv(setting, "/external/interpreter")
    wheels: dict[str, Path] = {}
    interpreters: dict[str, Path] = {}

    def package(
        run: EvidenceRun, name: str, command: tuple[str, ...], *, acceptance: bool
    ) -> bool:
        assert acceptance and "--retain-installation" in command
        kind = name.removeprefix("package-")
        assert kind in vars_by_lane
        store = run.path / name / "checks" / "package_release"
        store.mkdir(parents=True)
        wheel = store / "number_compiler.whl"
        with zipfile.ZipFile(wheel, "w") as archive:
            archive.write(
                kernels / "__init__.py", "number_compiler/kernels/__init__.py"
            )
            if kind == "native":
                assert "--all-native-extensions" in command
                for extension in EXTENSION_FLAGS:
                    archive.writestr(
                        f"number_compiler/kernels/{extension}{suffix}",
                        b"native test ABI",
                    )
            else:
                assert "--pure-python" in command
        venv = store / "installed" / "environment"
        relative = "Scripts/python.exe" if os.name == "nt" else "bin/python"
        python = venv / relative
        python.parent.mkdir(parents=True)
        python.touch()
        (venv / "pyvenv.cfg").touch()
        identity = wheel.stat()
        receipt = {
            "wheel": wheel.name,
            "wheel_sha256": hashlib.sha256(wheel.read_bytes()).hexdigest(),
            "wheel_file_identity": [
                identity.st_dev,
                identity.st_ino,
                identity.st_ctime_ns,
            ],
            "installed_python": str(python),
        }
        (store / "verification.json").write_text(json.dumps(receipt))
        wheels[kind], interpreters[kind] = wheel, python
        return True

    def run_tests(run: EvidenceRun) -> None:
        with native_stage.acceptance_native(
            run, package, enabled=True, installed_pair=True
        ) as ready:
            assert ready
            for kind, setting in vars_by_lane.items():
                assert os.environ[setting] == str(interpreters[kind])
            assert all(
                (kernels / (extension + suffix)).exists()
                for extension in EXTENSION_FLAGS
            )
            if replacement is not None:
                wheel = wheels[replacement]
                old = wheel.with_suffix(".retained")
                wheel.rename(old)
                shutil.copyfile(old, wheel)

    with EvidenceRun(
        root=repository, output_dir=tmp_path / "evidence", evidence_mode="acceptance"
    ) as run:
        if replacement is None:
            run_tests(run)
        else:
            with pytest.raises(ValueError, match="tested wheel changed"):
                run_tests(run)
        for setting in vars_by_lane.values():
            assert os.environ[setting] == "/external/interpreter"
        steps = run.manifest["steps"]
        assert is_object_list(steps)
        pairs = [
            row
            for row in steps
            if is_object_dictionary(row) and row.get("name") == "installed-wheel-pair"
        ]
        if replacement is None:
            assert len(pairs) == 1
            for kind, wheel in wheels.items():
                identity = wheel.stat()
                assert pairs[0][f"{kind}_wheel"] == {
                    "path": wheel.relative_to(run.path).as_posix(),
                    "sha256": hashlib.sha256(wheel.read_bytes()).hexdigest(),
                    "extensions": list(EXTENSION_FLAGS) if kind == "native" else [],
                    "file_identity": [
                        identity.st_dev,
                        identity.st_ino,
                        identity.st_ctime_ns,
                    ],
                }
        else:
            assert pairs == []
        assert not any(
            (kernels / (extension + suffix)).exists() for extension in EXTENSION_FLAGS
        )
