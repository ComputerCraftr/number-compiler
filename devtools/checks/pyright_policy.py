"""Deterministic source discovery and bounded command construction for Pyright."""

from __future__ import annotations

import hashlib
import importlib.metadata
import json
import math
import os
import re
import shutil
import sys
import tomllib
from collections.abc import Iterable, Mapping
from pathlib import Path

from devtools.checks.guard_output import python_argv
from devtools.checks.source_discovery import authored_files
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list,
    string_keyed_mapping,
)

MAX_PYRIGHT_BATCH_FILES = 200
PYRIGHT_OUTPUT_LIMIT_BYTES = 32 * 1024**2
NODE_EXECUTABLE_ENV = "NUMBER_COMPILER_NODE"


def pyright_sources(root: Path) -> tuple[Path, ...]:
    """Return every authored Python source selected by the shared config."""
    resolved_root = root.resolve()
    selected_roots = {"src", "tests", "devtools"}
    return tuple(
        sorted(
            path
            for path in authored_files(resolved_root)
            if path.suffix in {".py", ".pyi"}
            and path.relative_to(resolved_root).parts
            and path.relative_to(resolved_root).parts[0] in selected_roots
        )
    )


def pyright_batches(
    files: Iterable[Path], *, maximum: int = MAX_PYRIGHT_BATCH_FILES
) -> tuple[tuple[Path, ...], ...]:
    """Partition a stable file list without dropping or duplicating a path."""
    if type(maximum) is not int or not 1 <= maximum <= MAX_PYRIGHT_BATCH_FILES:
        raise ValueError(f"batch maximum must be in 1..{MAX_PYRIGHT_BATCH_FILES}")
    ordered = tuple(sorted(set(files)))
    return tuple(
        ordered[start : start + maximum] for start in range(0, len(ordered), maximum)
    )


def node_executable() -> Path | None:
    """Resolve Node from an explicit toolchain setting or the process PATH."""
    configured = os.environ.get(NODE_EXECUTABLE_ENV)
    candidate = shutil.which(configured) if configured else shutil.which("node")
    if candidate is None:
        return None
    path = Path(candidate).resolve()
    if not path.is_file() or not os.access(path, os.X_OK):
        return None
    return path


def node_digest(node: Path) -> str:
    """Hash the selected Node executable while checking its filesystem identity."""
    path = node.resolve(strict=True)
    if not path.is_file():
        raise ValueError("Node is not a regular file")
    before = path.stat()
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    after = path.stat()
    if (
        before.st_dev,
        before.st_ino,
        before.st_size,
        before.st_mtime_ns,
        before.st_ctime_ns,
    ) != (
        after.st_dev,
        after.st_ino,
        after.st_size,
        after.st_mtime_ns,
        after.st_ctime_ns,
    ):
        raise ValueError("Node changed while hashing")
    return digest.hexdigest()


def pinned_pyright_version(root: Path) -> str:
    """Read the exact Pyright wheel requirement from the project metadata."""
    data: object = tomllib.loads(
        (root.resolve() / "pyproject.toml").read_text(encoding="utf-8")
    )
    top = string_keyed_mapping(data)
    project = string_keyed_mapping(top.get("project")) if top is not None else None
    optional = (
        string_keyed_mapping(project.get("optional-dependencies"))
        if project is not None
        else None
    )
    entries = optional.get("dev") if optional is not None else None
    if not is_object_list(entries):
        raise ValueError("project must declare Pyright in dev requirements")
    versions = [
        match.group(1)
        for value in entries
        if isinstance(value, str)
        and (match := re.fullmatch(r"pyright==([0-9]+\.[0-9]+\.[0-9]+)", value))
    ]
    if len(versions) != 1:
        raise ValueError("project must declare one exact Pyright pin")
    return versions[0]


def pyright_version(root: Path) -> str:
    """Return the installed wheel version when available."""
    del root
    try:
        return importlib.metadata.version("pyright")
    except importlib.metadata.PackageNotFoundError:
        return "unavailable"


def pyright_entrypoint(root: Path) -> Path:
    """Locate the selected interpreter's bundled, version-pinned checker."""
    expected = pinned_pyright_version(root)
    if pyright_version(root) != expected:
        raise RuntimeError("installed Pyright wheel does not match the pinned version")
    from verified_tooling.quality.pyright_runtime import PYRIGHT, resolve

    if expected != PYRIGHT:
        raise ValueError("project and shared Pyright pins differ")
    entry = resolve().script.resolve(strict=True)
    package = entry.parent
    if not entry.is_relative_to(Path(sys.prefix).resolve()) or not entry.is_file():
        raise ValueError("Pyright wheel is not in the active environment")
    data: object = json.loads((package / "package.json").read_text(encoding="utf-8"))
    fields = string_keyed_mapping(data)
    if fields is None or fields.get("version") != expected:
        raise ValueError("bundled Pyright package version differs from the wheel pin")
    return entry


def pyright_command(
    root: Path,
    files: Iterable[Path],
    *,
    node: Path | None = None,
    node_sha256: str | None = None,
    config: Path | None = None,
) -> tuple[str, ...]:
    """Build one guarded command with the selected interpreter and exact files."""
    executable = node or node_executable()
    if executable is None:
        raise FileNotFoundError(
            f"Node was not found; set {NODE_EXECUTABLE_ENV} or add Node to PATH"
        )
    digest = node_digest(executable) if node_sha256 is None else node_sha256
    if re.fullmatch(r"[0-9a-f]{64}", digest) is None:
        raise ValueError("invalid Node SHA-256")
    source_root = root.resolve()
    relative_files = tuple(
        sorted(path.resolve().relative_to(source_root).as_posix() for path in files)
    )
    if not relative_files:
        raise ValueError("Pyright batch cannot be empty")
    if len(relative_files) > MAX_PYRIGHT_BATCH_FILES:
        raise ValueError(
            f"Pyright batch exceeds the {MAX_PYRIGHT_BATCH_FILES}-file policy"
        )
    return tuple(
        python_argv(
            "source",
            "-m",
            "devtools.checks.pyright_guard",
            "--worker",
            "--node",
            str(executable),
            "--node-sha256",
            digest,
            *(("--config", str(config)) if config is not None else ()),
            "--",
            *relative_files,
        )
    )


def diagnostics_are_clean(payload: object) -> bool:
    """Treat every emitted Pyright diagnostic severity as a finding."""
    diagnostic_data = string_keyed_mapping(payload)
    if diagnostic_data is None:
        return False
    diagnostics = diagnostic_data.get("generalDiagnostics")
    return isinstance(diagnostics, list) and not diagnostics


def validate_pyright_output(
    payload: object, *, expected_version: str, expected_root_count: int
) -> tuple[Mapping[str, object] | None, str | None]:
    """Validate the exact Pyright output contract and its analyzed-root count."""
    if type(expected_root_count) is not int or expected_root_count < 1:
        return None, "Pyright batch root count must be a positive integer"
    result = string_keyed_mapping(payload)
    if result is None:
        return None, "Pyright output must be a JSON object"
    version_value = result.get("version")
    if type(version_value) is not str or version_value != expected_version:
        return None, "Pyright output version does not match the pinned executable"
    summary = string_keyed_mapping(result.get("summary"))
    if summary is None:
        return None, "Pyright output summary must be a JSON object"
    files_analyzed = summary.get("filesAnalyzed")
    if type(files_analyzed) is not int or files_analyzed != expected_root_count:
        return (
            None,
            "Pyright analyzed a different number of roots than the batch contains",
        )
    count_fields = {
        "error": "errorCount",
        "warning": "warningCount",
        "information": "informationCount",
    }
    counts: dict[str, int] = {}
    for count_severity, field in count_fields.items():
        count = summary.get(field)
        if type(count) is not int or count < 0:
            return None, f"Pyright summary field {field} must be a nonnegative integer"
        counts[count_severity] = count
    elapsed = summary.get("timeInSec")
    if type(elapsed) is int:
        if elapsed < 0:
            return None, "Pyright summary timeInSec must be a nonnegative number"
    elif type(elapsed) is float:
        if not math.isfinite(elapsed) or elapsed < 0:
            return None, "Pyright summary timeInSec must be a nonnegative number"
    else:
        return None, "Pyright summary timeInSec must be a nonnegative number"
    diagnostics = result.get("generalDiagnostics")
    if not is_object_list(diagnostics):
        return None, "Pyright generalDiagnostics must be a JSON array"
    observed = dict.fromkeys(count_fields, 0)
    for diagnostic in diagnostics:
        diagnostic_data = string_keyed_mapping(diagnostic)
        if diagnostic_data is None:
            return None, "Pyright diagnostic entry must be a JSON object"
        diagnostic_severity = diagnostic_data.get("severity")
        if type(diagnostic_severity) is not str or diagnostic_severity not in observed:
            return None, "Pyright diagnostic has an unsupported severity"
        observed[diagnostic_severity] += 1
    if observed != counts:
        return None, "Pyright summary diagnostic counts do not match its rows"
    return summary, None
