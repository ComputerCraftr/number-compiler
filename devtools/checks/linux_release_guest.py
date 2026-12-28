"""Run the exact-source Linux release check inside its fenced offline guest."""

from __future__ import annotations

import argparse
import os
import platform
import re
import runpy
import shutil
import subprocess
import sys
from pathlib import Path
from typing import cast

_REVISION = re.compile(r"[0-9a-f]{40}(?:[0-9a-f]{24})?\Z")


def _checked_source(source: Path, revision: str) -> None:
    if not _REVISION.fullmatch(revision) or source.is_symlink() or not source.is_dir():
        raise ValueError("guest source and full Git revision are required")
    env = {**os.environ, "GIT_NO_REPLACE_OBJECTS": "1"}

    def git(*args: str) -> str:
        result = subprocess.run(
            ["git", "-C", str(source), *args],
            check=True,
            capture_output=True,
            text=True,
            timeout=60,
            env=env,
        )
        return result.stdout.strip()

    if git("rev-parse", "--verify", "HEAD^{commit}") != revision:
        raise ValueError("guest source revision differs")
    if git("status", "--porcelain=v1", "--untracked-files=all"):
        raise ValueError("guest source is not clean")


def run_guest(
    revision: str, *, source: Path, work: Path, deps: Path, evidence: Path
) -> None:
    """Build native and pure wheels from clean copies; the host owns teardown."""
    _checked_source(source, revision)
    if not deps.is_dir() or not evidence.is_dir() or not work.is_dir():
        raise ValueError("guest work, dependency and evidence directories are required")
    # The Git-pinned mount is authenticated before importing its shared tools.
    sys.path.insert(0, str(source))
    from verified_tooling.process import python_process as process

    from devtools.checks.linux_installed_check import run_installed_checks

    raw_flags: object = runpy.run_path(
        str(source / "src/number_compiler/kernels/_native_build.py")
    ).get("EXTENSION_FLAGS")
    if type(raw_flags) is not dict:
        raise ValueError("native build flag inventory is missing")
    flags = cast(dict[object, object], raw_flags)
    if not flags or any(
        type(key) is not str or type(value) is not str for key, value in flags.items()
    ):
        raise ValueError("native build flag inventory is empty or invalid")
    native_flags = tuple(cast(str, flag) for flag in flags.values())
    environment = process.python_env(
        {
            **os.environ,
            "PIP_NO_INDEX": "1",
            "PIP_FIND_LINKS": str(deps),
            "PIP_DISABLE_PIP_VERSION_CHECK": "1",
        }
    )
    (evidence / "system.txt").write_text(platform.system() + "\n", encoding="utf-8")
    (evidence / "architecture.txt").write_text(
        platform.machine() + "\n", encoding="utf-8"
    )
    (evidence / "python-version.txt").write_text(
        "Python " + platform.python_version() + "\n", encoding="utf-8"
    )
    source_copy = work / "source"
    shutil.copytree(source, source_copy, symlinks=True)
    _checked_source(source_copy, revision)
    source_env = {**environment, "PYTHONPATH": str(source_copy / "src")}
    for module in (
        "devtools.checks.proof_source_policy",
        "devtools.verification.check_seed196_cut5631",
    ):
        process.run(
            process.python_argv("source", "-m", module),
            cwd=source_copy,
            env=source_env,
            check=True,
        )
    for mode in ("native", "pure"):
        clone = work / mode
        shutil.copytree(source_copy, clone, symlinks=True)
        _checked_source(clone, revision)
        flag = "1" if mode == "native" else "0"
        mode_env = {**environment, **dict.fromkeys(native_flags, flag)}
        destination = evidence / mode
        if not destination.is_dir() or any(destination.iterdir()):
            raise ValueError("guest wheel output must be an empty directory")
        process.run(
            process.python_argv(
                "source",
                "-m",
                "pip",
                "wheel",
                "--no-deps",
                "--wheel-dir",
                str(destination),
                ".",
            ),
            cwd=clone,
            env=mode_env,
            check=True,
        )
        wheels = tuple(destination.glob("*.whl"))
        if len(wheels) != 1 or wheels[0].is_symlink() or not wheels[0].is_file():
            raise ValueError(
                "guest wheel build must produce exactly one ordinary wheel"
            )
        venv = work / f"venv-{mode}"
        process.run(
            process.python_argv("source", "-m", "venv", str(venv)),
            cwd=work,
            env=mode_env,
            check=True,
        )
        interpreter = str(venv / "bin/python")
        process.run(
            process.python_argv(
                "source",
                "-m",
                "pip",
                "install",
                "--no-deps",
                "--no-compile",
                str(wheels[0]),
                executable=interpreter,
            ),
            cwd=evidence,
            env=mode_env,
            check=True,
        )
        run_installed_checks(
            venv / "bin", source_copy / "tests/validation", mode, evidence
        )
        inventory_env = {
            **mode_env,
            "NUMBER_COMPILER_ENABLE_NATIVE_POWER_QUOTIENT": "1",
        }
        result = process.run(
            process.python_argv(
                "isolated",
                str(source / "tests/validation/runtime/linux_native_inventory.py"),
                mode,
                executable=interpreter,
            ),
            cwd=evidence,
            env=inventory_env,
            check=True,
            capture_output=True,
            text=True,
        )
        if not result.stdout.strip():
            raise ValueError("guest native inventory is empty")
        (evidence / f"{mode}-inventory.json").write_text(
            result.stdout, encoding="utf-8"
        )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revision")
    args = parser.parse_args()
    run_guest(
        args.revision,
        source=Path("/source"),
        work=Path("/tmp"),
        deps=Path("/deps"),
        evidence=Path("/evidence"),
    )


if __name__ == "__main__":
    main()
