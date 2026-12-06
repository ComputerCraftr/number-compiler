"""Stage bounded untrusted CRT head proposals for explicit Isabelle audits."""

from __future__ import annotations

import hashlib
import os
import shutil
import stat
import sys
import tempfile
from collections.abc import Mapping
from pathlib import Path
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from devtools.checks.pyright_runner import ExecuteCommand
    from devtools.runs import EvidenceRun

PINS = {
    "source.xml": "475cfad2418c1c133375f63f7fecfafebed34f08f4bf545af783397b1a743d4f",
    "heads.xml": "c4f03983382a81dd171caa56ae7fc33b35cb8d85531298de49e07d7b445fd9f6",
    "outcomes.xml": "4a9fbbd7e5c8cb78114183e158e5443b2c98dc6f44701ab4f3a6810abacf2083",
    "classes.xml": "d31d480a13c13c1743f4ea7b2f189ef688ce9c7e0692811ec4ac721b25f1b2b5",
}
BOUNDS = {
    "source.xml": 5_000_000,
    "heads.xml": 100_000,
    "outcomes.xml": 5_000_000,
    "classes.xml": 5_000_000,
}

SHARED_PINS = {
    "control.xml": "94859531b27e8561ebfbcba20645a2c0ed160bcf445ae58a345b27875f7c7be3",
    "summary.xml": "a571df6b6223d5885bd230232cd53c748f45375dabdc205ed1afdadc311ad819",
}
SHARED_BOUNDS = {"control.xml": 5_000_000, "summary.xml": 5_000_000}


def verify_inputs(
    directory: Path,
    pins: Mapping[str, str] | None = None,
    bounds: Mapping[str, int] | None = None,
) -> None:
    pins = PINS if pins is None else pins
    bounds = BOUNDS if bounds is None else bounds
    info = directory.lstat()
    if (
        not stat.S_ISDIR(info.st_mode)
        or info.st_uid != os.getuid()
        or info.st_mode & 0o022
    ):
        raise ValueError("CRT head input directory is not owned and write-protected")
    if {path.name for path in directory.iterdir()} != set(pins):
        raise ValueError("CRT head input directory has missing or foreign files")
    for name, expected in pins.items():
        path = directory / name
        info = path.lstat()
        if (
            not stat.S_ISREG(info.st_mode)
            or info.st_uid != os.getuid()
            or info.st_nlink != 1
            or info.st_mode & 0o022
            or info.st_size > bounds[name]
        ):
            raise ValueError(f"invalid CRT head input: {name}")
        with path.open("rb") as stream:
            digest = hashlib.file_digest(stream, "sha256").hexdigest()
        if digest != expected:
            raise ValueError(f"CRT head input digest mismatch: {name}")


def _stage_bundle(
    run: EvidenceRun,
    *,
    acceptance: bool,
    execute: ExecuteCommand,
    name: str,
    directory: str,
    module: str,
    pins: Mapping[str, str],
    bounds: Mapping[str, int],
    shared: bool,
) -> bool:
    """Use the stable, leased checkout sibling; never write into a checkout."""
    from devtools.checks.isabelle_cache import active_isabelle_cache
    from devtools.git_source import git_source

    lease = active_isabelle_cache()
    if (
        not acceptance
        or lease is None
        or lease.retired
        or run.root != lease.root / "worktree"
        or git_source(run.root) != lease.source
    ):
        raise ValueError(
            "CRT head proofs require an acceptance --isabelle-cache checkout"
        )
    cache = lease.root
    target = cache / directory
    if target.exists() or target.is_symlink():
        verify_inputs(target, pins, bounds)
        run.record({"name": name, "outcome": "authenticated-reuse"})
        return True
    staging = Path(tempfile.mkdtemp(prefix=f".{name}-", dir=cache))
    cleanup_safe = False
    try:
        arguments = (
            (
                str(staging / "control.xml"),
                str(staging / "summary.xml"),
                "--format",
                "xml",
            )
            if shared
            else (str(staging),)
        )
        command = (sys.executable, "-m", module, *arguments)
        generated = execute(
            run, f"{name.removesuffix('s')}-generation", command, acceptance=True
        )
        cleanup_safe = True
        if not generated:
            return False
        verify_inputs(staging, pins, bounds)
        if target.exists() or target.is_symlink():
            raise ValueError("CRT head input destination appeared during generation")
        os.rename(staging, target)
        run.record({"name": name, "outcome": "authenticated-generated"})
        return True
    finally:
        if cleanup_safe and staging.exists():
            shutil.rmtree(staging)


def stage(run: EvidenceRun, *, acceptance: bool, execute: ExecuteCommand) -> bool:
    """Stage the source/head proposal bundle under the active cache lease."""
    return _stage_bundle(
        run,
        acceptance=acceptance,
        execute=execute,
        name="crt-head-inputs",
        directory="comma-head-source-input",
        module="devtools.experiments.comma.source_structural_receipts",
        pins=PINS,
        bounds=BOUNDS,
        shared=False,
    )


def stage_representatives(
    run: EvidenceRun, *, acceptance: bool, execute: ExecuteCommand
) -> bool:
    """Stage the representative control and summary proposal bundle."""
    return _stage_bundle(
        run,
        acceptance=acceptance,
        execute=execute,
        name="crt-representative-inputs",
        directory="comma-crt-shared-input",
        module="devtools.experiments.comma.source_first_dag_receipts",
        pins=SHARED_PINS,
        bounds=SHARED_BOUNDS,
        shared=True,
    )
