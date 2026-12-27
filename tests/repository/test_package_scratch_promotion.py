"""Package output keeps its executed source identity across promotion."""

import hashlib
import json
import os
import tempfile
from collections.abc import Callable
from pathlib import Path
from typing import Any, cast

import pytest

from devtools.checks import acceptance_native, release_lane_evidence
from devtools.checks.artifact_promotion import PromotionEvidence, promote_artifacts
from devtools.checks.durable_receipts import AnchoredRun
from devtools.checks.installed_distribution import wheel_file_identity
from devtools.checks.release_lane_evidence import validate_package_guard
from devtools.checks.validation_policy import (
    POLICY_VERSION,
    PYTHON_MEMORY_BYTES,
    PYTHON_TEST_SECONDS,
)
from devtools.runs import EvidenceRun
from tests.support.private_attributes import private_test_attribute


def test_package_scratch_promotion(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from devtools.checks import package_scratch

    registry = tmp_path / "registry"
    registry.mkdir(mode=0o700)

    def fixture_registry(_root: Path) -> Path:
        return registry

    monkeypatch.setattr(package_scratch, "_registry", fixture_registry)
    scratch = tmp_path / "scratch"
    scratch.mkdir()
    alias = tmp_path / "alias"
    alias.symlink_to(scratch, target_is_directory=True)
    monkeypatch.setattr(tempfile, "tempdir", str(alias))
    output = tmp_path.resolve() / "durable"
    output.mkdir(mode=0o700)
    source = {"git_dirty": False, "git_tree": "fixture"}

    class Anchor:
        fd = os.open(output, os.O_RDONLY | os.O_DIRECTORY)

        def check(self) -> None:
            assert os.fstat(self.fd).st_ino == output.stat().st_ino

    anchor = Anchor()

    class Run:
        root = tmp_path
        path = output
        durable = True
        manifest: dict[str, Any] = {"steps": []}

        def record(self, row: dict[str, object]) -> None:
            self.manifest["steps"].append(row)

        def promote_tree(
            self, scratch: Path, inventory: dict[str, str], guard: dict[str, Any]
        ) -> dict[str, object]:
            facts = PromotionEvidence(
                tuple(guard["command"]),
                guard["git_source_before"],
                guard["git_source_after"],
                guard["outcome"],
                guard["child_returncode"],
                guard["cleanup_confirmed"],
            )
            return promote_artifacts(
                scratch, cast(AnchoredRun, anchor), inventory, facts
            )

    run = Run()

    def execute(
        _run: EvidenceRun, name: str, command: tuple[str, ...], **_kwargs: object
    ) -> bool:
        destination = (
            Path(command[command.index("--output-dir") + 1]).resolve()
            / "checks"
            / "package_release"
        )
        destination.mkdir(parents=True)
        wheel = destination / "fixture.whl"
        wheel.write_bytes(b"fixture wheel")
        environment = destination / "installed" / "environment"
        (environment / "bin").mkdir(parents=True)
        (environment / "bin/python").write_text("fixture")
        (environment / "pyvenv.cfg").write_text("fixture")
        (destination / "verification.json").write_text(
            json.dumps(
                {
                    "wheel": wheel.name,
                    "wheel_sha256": hashlib.sha256(wheel.read_bytes()).hexdigest(),
                    "wheel_file_identity": list(wheel_file_identity(wheel)),
                    "installed_python": str(environment / "bin/python"),
                }
            )
        )
        run.record(
            {
                "name": name,
                "command": list(command),
                "git_source_before": source,
                "git_source_after": source,
                "git_state_stable_for_mode": True,
                "git_revision_stable": True,
                "outcome": "completed",
                "process_outcome": "completed",
                "child_returncode": 0,
                "cleanup_confirmed": True,
                "policy_version": POLICY_VERSION,
                "timeout_seconds": PYTHON_TEST_SECONDS,
                "memory_bytes": PYTHON_MEMORY_BYTES,
                "evidence_mode": "acceptance",
            }
        )
        return True

    try:
        build = cast(
            Callable[..., Any],
            private_test_attribute(acceptance_native, "_build_verified_wheel"),
        )
        result = build(
            cast(EvidenceRun, run), execute, "native", retain_installation=True
        )
        assert result is not None and result.path.is_relative_to(output)
        assert (
            result.installed_python is not None
            and not result.installed_python.is_relative_to(output)
        )
        guard, promotion = run.manifest["steps"]
        validate_package_guard(output, "native", guard, source, promotion)
        assert promotion["source_wheel_identity"] != list(
            wheel_file_identity(result.path)
        )
        with pytest.raises(ValueError):
            validate_package_guard(
                output,
                "native",
                guard,
                source,
                {**promotion, "source": {"git_dirty": False, "git_tree": "wrong"}},
            )
        with pytest.raises(ValueError):
            validate_package_guard(
                output,
                "native",
                {**guard, "cleanup_confirmed": False},
                source,
                promotion,
            )
        with pytest.raises(ValueError):
            validate_package_guard(
                output,
                "native",
                guard,
                source,
                {**promotion, "scratch_destination": str(output / "other")},
            )
        assert result.scratch_root is not None
        assert result.scratch_lease is not None
        result.scratch_lease.close(safe=True)
    finally:
        os.close(anchor.fd)


def test_durable_wheel_pair_cannot_omit_promotion(tmp_path: Path) -> None:
    source = {"git_dirty": False, "git_tree": "fixture"}
    pair = {
        "name": "installed-wheel-pair",
        "outcome": "completed",
        "git_source": source,
    }
    with pytest.raises(ValueError, match="lacks promoted package evidence"):
        wheel_pair = cast(
            Callable[..., Any],
            private_test_attribute(release_lane_evidence, "_wheel_pair"),
        )
        wheel_pair(tmp_path, (pair,), source, durable=True)
