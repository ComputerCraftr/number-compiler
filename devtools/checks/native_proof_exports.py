"""Bind generated Isabelle proof receipts to the exact packaged inputs."""

from __future__ import annotations

import tempfile
from collections.abc import Callable
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
from typing import Protocol

from devtools.checks.validation_policy import (
    ISABELLE_JAVA_OPTIONS,
    PYTHON_COMMAND,
    ExecutionPolicy,
)
from devtools.paths import isabelle_root
from devtools.runs import EvidenceRun
from number_compiler.arithmetic.contracts.input_validation import is_object_list


class _GuardedExport(Protocol):
    def __call__(
        self,
        run: EvidenceRun,
        name: str,
        command: tuple[str, ...],
        policy: ExecutionPolicy,
        *,
        acceptance: bool,
    ) -> bool: ...


@dataclass(frozen=True, slots=True)
class NativeProofExport:
    name: str
    session: str
    theorem: str
    export_name: str
    package_path: str
    verify: Callable[[Path, Path], str]

    def check(
        self,
        run: EvidenceRun,
        executable: str,
        execute: _GuardedExport,
        *,
        acceptance: bool,
    ) -> bool:
        step = f"{self.name}-native-export"
        scratch = (
            tempfile.TemporaryDirectory(prefix="number-compiler-export-")
            if run.durable
            else None
        )
        directory = Path(scratch.name) if scratch is not None else run.path / step
        if scratch is None:
            directory.mkdir()
        theory = self.theorem.rpartition(".")[0]
        command = (
            executable,
            "env",
            f"ISABELLE_TOOL_JAVA_OPTIONS={ISABELLE_JAVA_OPTIONS}",
            executable,
            "export",
            "-n",
            "-d",
            str(isabelle_root(run.root)),
            "-O",
            str(directory),
            "-x",
            f"{self.session}.{theory}:{self.export_name}",
            self.session,
        )
        if not execute(run, step, command, PYTHON_COMMAND, acceptance=acceptance):
            return False
        package_identity = f"{self.name}-native-package-identity"
        try:
            if scratch is not None:
                from devtools.checks.artifact_promotion import snapshot_tree

                with tempfile.TemporaryDirectory(
                    prefix="number-compiler-export-validated-"
                ) as temp:
                    snapshot = Path(temp)
                    checked = snapshot / step
                    checked.mkdir(mode=0o700)
                    inventory = snapshot_tree(directory, checked)
                    digest = self.verify(
                        checked,
                        run.root / "src" / "number_compiler" / self.package_path,
                    )
                    steps = run.manifest["steps"]
                    if not is_object_list(steps):
                        raise ValueError("export guard inventory is malformed")
                    guards = [
                        row
                        for row in steps
                        if isinstance(row, dict) and row.get("name") == step
                    ]
                    if len(guards) != 1 or guards[0].get("command") != list(command):
                        raise ValueError(
                            "export command does not match guarded execution"
                        )
                    promotion = run.promote_tree(
                        snapshot,
                        {f"{step}/{name}": value for name, value in inventory.items()},
                        guards[0],
                    )
                    self.verify(
                        run.path / step,
                        run.root / "src" / "number_compiler" / self.package_path,
                    )
                    run.record(
                        {
                            "name": f"{step}-promotion",
                            "outcome": "verified",
                            **promotion,
                        }
                    )
            else:
                digest = self.verify(
                    directory, run.root / "src" / "number_compiler" / self.package_path
                )
        except (OSError, ValueError) as error:
            run.record(
                {"name": package_identity, "outcome": "rejected", "detail": str(error)}
            )
            return False
        if scratch is not None:
            scratch.cleanup()
        run.record(
            {
                "name": package_identity,
                "outcome": "verified",
                "artifact_sha256": digest,
                "export_name": self.export_name,
                "package_path": self.package_path,
            }
        )
        return True


def exact_native_payload(
    export_root: Path, packaged_asset: Path, export_name: str, label: str
) -> tuple[bytes, str]:
    """Read exactly one native export and require byte-identical package data."""
    candidates = tuple(sorted(export_root.rglob(export_name)))
    if len(candidates) != 1 or not candidates[0].is_file():
        found = ", ".join(str(path) for path in candidates) or "none"
        raise ValueError(
            f"expected one {label} from the native build: "
            f"{export_name} under {export_root}; found {found}"
        )
    native_path = candidates[0]
    native = native_path.read_bytes()
    try:
        packaged = packaged_asset.read_bytes()
    except FileNotFoundError as error:
        raise ValueError(
            f"packaged {label} missing for native export {native_path}: {packaged_asset}"
        ) from error
    native_digest = sha256(native).hexdigest()
    if native != packaged:
        packaged_digest = sha256(packaged).hexdigest()
        raise ValueError(
            f"packaged {label} differs from the native export: "
            f"{packaged_asset} sha256={packaged_digest}; "
            f"{native_path} sha256={native_digest}"
        )
    return native, native_digest
