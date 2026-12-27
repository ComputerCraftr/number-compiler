"""Stage same-run native extensions for source acceptance in an isolated checkout."""

from __future__ import annotations

import json
import os
import stat
import sys
import sysconfig
import tempfile
import zipfile
from collections.abc import Callable, Generator
from contextlib import ExitStack, contextmanager
from dataclasses import dataclass, replace
from pathlib import Path
from typing import TYPE_CHECKING

from devtools.checks.installed_distribution import (
    validate_wheel_contents,
    wheel_file_identity,
)
from devtools.checks.package_scratch import PackageScratch, claim_package_scratch
from devtools.checks.test_run_evidence import file_sha256
from devtools.git_source import git_source
from devtools.runs import promotion_guard
from number_compiler.arithmetic.contracts.input_validation import string_keyed_mapping
from number_compiler.kernels._native_build import EXTENSION_FLAGS

if TYPE_CHECKING:
    from devtools.runs import EvidenceRun


@contextmanager
def staged_native_wheel(
    root: Path, wheel: Path, extensions: tuple[str, ...], *, verified_sha256: str
) -> Generator[str, None, None]:
    """Validate one wheel against its source and stage only its native ABI members."""
    suffix = sysconfig.get_config_var("EXT_SUFFIX")
    if not isinstance(suffix, str) or not suffix or not extensions:
        raise ValueError("native source checks require a known ABI and extensions")
    if (
        len(set(extensions)) != len(extensions)
        or not set(extensions) <= EXTENSION_FLAGS.keys()
    ):
        raise ValueError("invalid native source extension selection")
    source = root / "src"
    kernels = source / "number_compiler" / "kernels"
    if kernels.is_symlink() or not kernels.is_dir():
        raise ValueError("native source destination is not an ordinary directory")
    before = file_sha256(wheel)
    if before != verified_sha256:
        raise ValueError("native wheel differs from its verification receipt")
    validate_wheel_contents(wheel, source, extensions=extensions)
    if file_sha256(wheel) != before:
        raise ValueError("native wheel changed during source validation")
    names = tuple(name + suffix for name in extensions)
    targets = tuple(kernels / name for name in names)
    if any(path.exists() or path.is_symlink() for path in targets):
        raise ValueError("native source destination already contains an extension")
    directory = kernels.lstat()
    created: list[tuple[Path, os.stat_result]] = []
    with ExitStack() as open_files:
        try:
            with zipfile.ZipFile(wheel) as archive:
                for name, target in zip(names, targets, strict=True):
                    stream = open_files.enter_context(target.open("xb"))
                    # Record identity before writing so partial writes are also owned.
                    created.append((target, os.fstat(stream.fileno())))
                    stream.write(archive.read(f"number_compiler/kernels/{name}"))
                    stream.flush()
                    created[-1] = (target, os.fstat(stream.fileno()))
            if file_sha256(wheel) != before:
                raise ValueError("native wheel changed during extension staging")
            yield before
        finally:
            current_directory = kernels.lstat()
            if not stat.S_ISDIR(current_directory.st_mode) or (
                current_directory.st_dev,
                current_directory.st_ino,
            ) != (directory.st_dev, directory.st_ino):
                raise ValueError("native staging directory was replaced")
            for target, identity in created:
                try:
                    current = target.lstat()
                except FileNotFoundError as error:
                    raise ValueError("staged native extension disappeared") from error
                if not stat.S_ISREG(current.st_mode) or (
                    current.st_dev,
                    current.st_ino,
                ) != (identity.st_dev, identity.st_ino):
                    raise ValueError("staged native extension was replaced")
            for target, _identity in reversed(created):
                target.unlink()


def _close_package_scratch(scratch: PackageScratch) -> None:
    # An interrupted runner may leave descendants using the staging tree.
    scratch.close(safe=sys.exception() is None)


@dataclass(frozen=True)
class _VerifiedWheel:
    path: Path
    sha256: str
    identity: tuple[int, int, int]
    installed_python: Path | None
    scratch_root: Path | None = None
    scratch_lease: PackageScratch | None = None

    def check_current(self) -> None:
        if (
            wheel_file_identity(self.path) != self.identity
            or file_sha256(self.path) != self.sha256
        ):
            raise ValueError(f"tested wheel changed: {self.path.name}")

    def receipt(
        self, run: EvidenceRun, extensions: tuple[str, ...]
    ) -> dict[str, object]:
        self.check_current()
        return {
            "path": self.path.relative_to(run.path).as_posix(),
            "sha256": self.sha256,
            "extensions": list(extensions),
            "file_identity": list(self.identity),
        }


def _build_verified_wheel(
    run: EvidenceRun,
    execute: Callable[..., bool],
    kind: str,
    *,
    retain_installation: bool,
) -> _VerifiedWheel | None:
    with ExitStack() as cleanup:
        scratch = None
        lease = None
        if run.durable:
            lease = claim_package_scratch(run.root)
            scratch = lease.path
            cleanup.callback(_close_package_scratch, lease)
        binding = lease.bind_guard(run.path, kind) if lease is not None else None
        wheel = _verify_package(
            run, execute, kind, retain_installation, scratch, binding
        )
        if wheel is not None:
            if lease is not None:
                wheel = replace(wheel, scratch_lease=lease)
            cleanup.pop_all()
        return wheel


def _verify_package(
    run: EvidenceRun,
    execute: Callable[..., bool],
    kind: str,
    retain_installation: bool,
    scratch_root: Path | None,
    scratch_binding: dict[str, object] | None = None,
) -> _VerifiedWheel | None:
    step = f"package-{kind}"
    destination = (scratch_root or run.path) / step
    mode = "--all-native-extensions" if kind == "native" else "--pure-python"
    command = (
        sys.executable,
        "-m",
        "devtools.checks.package_release",
        mode,
        *(("--retain-installation",) if retain_installation else ()),
        "--output-dir",
        str(destination),
    )
    options: dict[str, object] = {"acceptance": True}
    if scratch_binding is not None:
        options["record_fields"] = {"package_scratch": scratch_binding}
    if not execute(run, step, command, **options):
        return None
    artifacts = destination / "checks" / "package_release"
    wheels = tuple(artifacts.glob("*.whl"))
    verification = string_keyed_mapping(
        json.loads((artifacts / "verification.json").read_text(encoding="utf-8"))
    )
    if (
        len(wheels) != 1
        or verification is None
        or verification.get("wheel") != wheels[0].name
    ):
        raise ValueError(f"{step} did not verify exactly one wheel")
    digest = verification.get("wheel_sha256")
    if not isinstance(digest, str):
        raise ValueError(f"{step} did not record its wheel digest")
    wheel = wheels[0]
    interpreter = None
    if retain_installation:
        venv = artifacts / "installed" / "environment"
        interpreter = venv / ("Scripts/python.exe" if os.name == "nt" else "bin/python")
        if (
            verification.get("installed_python") != str(interpreter)
            or not interpreter.is_file()
            or not (venv / "pyvenv.cfg").is_file()
        ):
            raise ValueError(f"{step} has no verified installed interpreter")
    original_identity = wheel_file_identity(wheel)
    result = _VerifiedWheel(wheel, digest, original_identity, interpreter)
    if retain_installation:
        if verification.get("wheel_file_identity") != list(result.identity):
            raise ValueError(f"{step} wheel was replaced after verification")
        result.check_current()
    if scratch_root is not None:
        from devtools.checks.artifact_promotion import snapshot_selected

        relative = wheel.relative_to(scratch_root).as_posix()
        verification_relative = (
            (artifacts / "verification.json").relative_to(scratch_root).as_posix()
        )
        with tempfile.TemporaryDirectory(
            prefix="number-compiler-package-validated-"
        ) as temp:
            snapshot = Path(temp)
            inventory = snapshot_selected(
                scratch_root, snapshot, (relative, verification_relative)
            )
            if inventory[relative] != digest:
                raise ValueError("snapshotted wheel differs from tested wheel")
            checked = json.loads((snapshot / verification_relative).read_text())
            if (
                checked != verification
                or file_sha256(wheel) != digest
                or wheel_file_identity(wheel) != original_identity
            ):
                raise ValueError("package evidence changed before promotion")
            promotion = run.promote_tree(
                snapshot, inventory, promotion_guard(run.manifest, step, command)
            )
        wheel = run.path / relative
        result = _VerifiedWheel(
            wheel, digest, wheel_file_identity(wheel), interpreter, scratch_root
        )
        result.check_current()
        run.record(
            {
                "name": f"{step}-promotion",
                "outcome": "verified",
                "scratch_destination": str(destination),
                "source_wheel_identity": list(original_identity),
                **promotion,
            }
        )
    return result


@contextmanager
def _installed_test_pair(
    native: _VerifiedWheel, pure: _VerifiedWheel
) -> Generator[None, None, None]:
    if native.installed_python is None or pure.installed_python is None:
        raise ValueError("installed tests require both verified interpreters")
    with installed_test_paths(native.installed_python, pure.installed_python):
        yield


@contextmanager
def installed_test_paths(native: Path, pure: Path) -> Generator[None, None, None]:
    """Scope installed interpreter roles to the running checks."""
    native_python = str(native)
    values = {
        "NUMBER_COMPILER_INSTALLED_PYTHON": native_python,
        "NUMBER_COMPILER_INSTALLED_COLLATZ_PYTHON": native_python,
        "NUMBER_COMPILER_INSTALLED_PURE_PYTHON": str(pure),
    }
    previous = {key: os.environ.get(key) for key in values}
    os.environ.update(values)
    try:
        yield
    finally:
        for key, value in previous.items():
            if value is None:
                os.environ.pop(key, None)
            else:
                os.environ[key] = value


@contextmanager
def acceptance_native(
    run: EvidenceRun,
    execute: Callable[..., bool],
    *,
    enabled: bool,
    installed_pair: bool = False,
    on_installed: Callable[[tuple[Path, Path]], None] | None = None,
) -> Generator[bool, None, None]:
    """Stage the verified native wheel and optionally own both installed test lanes."""
    if on_installed is not None and not installed_pair:
        raise ValueError("installed callback requires both verified wheels")
    if not enabled:
        if installed_pair:
            raise ValueError("installed wheel pairing requires acceptance staging")
        yield True
        return
    with ExitStack() as cleanup:
        native = _build_verified_wheel(
            run, execute, "native", retain_installation=installed_pair
        )
        if native is None:
            yield False
            return
        if native.scratch_root is not None:
            if native.scratch_lease is None:
                raise ValueError("package scratch identity missing")
            cleanup.callback(_close_package_scratch, native.scratch_lease)
        pure = None
        if installed_pair:
            pure = _build_verified_wheel(run, execute, "pure", retain_installation=True)
            if pure is None:
                yield False
                return
        if pure is not None and pure.scratch_root is not None:
            if pure.scratch_lease is None:
                raise ValueError("package scratch identity missing")
            cleanup.callback(_close_package_scratch, pure.scratch_lease)
        source = git_source(run.root)
        if source.dirty or source.as_dict() != run.manifest.get("git_source_before"):
            raise ValueError("native package source changed before staging")
        with staged_native_wheel(
            run.root, native.path, tuple(EXTENSION_FLAGS), verified_sha256=native.sha256
        ) as digest:
            run.record(
                {
                    "name": "native-source-stage",
                    "outcome": "completed",
                    "wheel_sha256": digest,
                    "extensions": list(EXTENSION_FLAGS),
                    "git_source": source.as_dict(),
                }
            )
            if pure is None:
                yield True
            else:
                with _installed_test_pair(native, pure):
                    if on_installed is not None:
                        native.check_current()
                        pure.check_current()
                        on_installed((native.path, pure.path))
                        native.check_current()
                        pure.check_current()
                    yield True
        if pure is not None:
            run.record(
                {
                    "name": "installed-wheel-pair",
                    "outcome": "completed",
                    "durable_promotion": run.durable,
                    "git_source": source.as_dict(),
                    "native_wheel": native.receipt(run, tuple(EXTENSION_FLAGS)),
                    "pure_wheel": pure.receipt(run, ()),
                }
            )
