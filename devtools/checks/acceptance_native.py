"""Stage same-run native extensions for source acceptance in an isolated checkout."""

from __future__ import annotations

import argparse
import json
import os
import stat
import subprocess
import sys
import sysconfig
import zipfile
from collections.abc import Callable, Generator
from contextlib import ExitStack, contextmanager
from pathlib import Path
from typing import TYPE_CHECKING

from devtools.checks.installed_distribution import validate_wheel_contents
from devtools.checks.test_run_evidence import file_sha256
from devtools.git_source import git_source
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


@contextmanager
def acceptance_native(
    run: EvidenceRun,
    execute: Callable[..., bool],
    *,
    enabled: bool,
) -> Generator[bool, None, None]:
    """Stage only the verified all-extension wheel produced in this guarded run."""
    if not enabled:
        yield True
        return
    destination = run.path / "package-native"
    command = (
        sys.executable,
        "-m",
        "devtools.checks.acceptance_native",
        "--build",
        str(destination),
    )
    if not execute(run, "package-native", command, acceptance=True):
        yield False
        return
    artifacts = destination / "checks" / "package_release"
    wheels = tuple(artifacts.glob("*.whl"))
    verification = string_keyed_mapping(
        json.loads((artifacts / "verification.json").read_text(encoding="utf-8"))
    )
    if (
        len(wheels) != 1
        or verification is None
        or verification.get("wheel") != wheels[0].name
        or type(verification.get("wheel_sha256")) is not str
    ):
        raise ValueError("native package stage did not verify exactly one wheel")
    source = git_source(run.root)
    if source.dirty or source.as_dict() != run.manifest.get("git_source_before"):
        raise ValueError("native package source changed before staging")
    verified_sha256 = verification["wheel_sha256"]
    assert isinstance(verified_sha256, str)
    with staged_native_wheel(
        run.root, wheels[0], tuple(EXTENSION_FLAGS), verified_sha256=verified_sha256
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
        yield True


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, required=True)
    arguments = parser.parse_args()
    environment = {**os.environ, **dict.fromkeys(EXTENSION_FLAGS.values(), "1")}
    return subprocess.run(
        (
            sys.executable,
            "-m",
            "devtools.checks.package_release",
            "--output-dir",
            str(arguments.build),
        ),
        env=environment,
        check=False,
    ).returncode


if __name__ == "__main__":
    raise SystemExit(main())
