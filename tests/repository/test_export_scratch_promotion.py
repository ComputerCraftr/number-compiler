"""Native exports enter durable evidence only after source comparison."""

import os
from pathlib import Path
from typing import Any, cast

from devtools.checks.artifact_promotion import PromotionEvidence, promote_artifacts
from devtools.checks.durable_receipts import AnchoredRun
from devtools.checks.native_proof_exports import NativeProofExport, exact_native_payload
from devtools.checks.validation_policy import ExecutionPolicy
from devtools.runs import EvidenceRun


def test_export_scratch_promotion(tmp_path: Path) -> None:
    root = tmp_path.resolve()
    source = root / "source" / "src" / "number_compiler"
    source.mkdir(parents=True)
    (source / "asset.json").write_bytes(b"proof export")
    output = root / "durable"
    output.mkdir(mode=0o700)

    class Anchor:
        fd = os.open(output, os.O_RDONLY | os.O_DIRECTORY)

        def check(self) -> None:
            assert os.fstat(self.fd).st_ino == output.stat().st_ino

    anchor = Anchor()

    class Run:
        path = output
        root = source.parents[1]
        durable = True
        manifest: dict[str, Any] = {"steps": []}

        def record(self, row: dict[str, object]) -> None:
            self.manifest["steps"].append(row)

        def promote_tree(
            self, scratch: Path, files: dict[str, str], guard: dict[str, Any]
        ) -> dict[str, object]:
            facts = PromotionEvidence(
                tuple(guard["command"]),
                guard["git_source_before"],
                guard["git_source_after"],
                "completed",
                0,
                True,
            )
            return promote_artifacts(scratch, cast(AnchoredRun, anchor), files, facts)

    holder = Run()

    def verify(export: Path, package: Path) -> str:
        return exact_native_payload(export, package, "export.json", "fixture")[1]

    spec = NativeProofExport(
        "fixture", "Session", "Theory.fact", "export.json", "asset.json", verify
    )

    def execute(
        run: EvidenceRun,
        name: str,
        command: tuple[str, ...],
        policy: ExecutionPolicy,
        *,
        acceptance: bool,
    ) -> bool:
        destination = Path(command[command.index("-O") + 1])
        (destination / "export.json").write_bytes(b"proof export")
        holder.record(
            {
                "name": name,
                "command": list(command),
                "git_source_before": {"git_dirty": False},
                "git_source_after": {"git_dirty": False},
            }
        )
        return True

    def wrong_export(
        run: EvidenceRun,
        name: str,
        command: tuple[str, ...],
        policy: ExecutionPolicy,
        *,
        acceptance: bool,
    ) -> bool:
        destination = Path(command[command.index("-O") + 1])
        (destination / "export.json").write_bytes(b"wrong")
        holder.record({"name": name, "command": list(command)})
        return True

    try:
        assert not spec.check(
            cast(EvidenceRun, holder), "/isabelle", wrong_export, acceptance=True
        )
        assert not (output / "fixture-native-export").exists()
        holder.manifest["steps"].clear()
        assert spec.check(
            cast(EvidenceRun, holder), "/isabelle", execute, acceptance=True
        )
        assert (
            output / "fixture-native-export" / "export.json"
        ).read_bytes() == b"proof export"
        assert any(
            row.get("name") == "fixture-native-export-promotion"
            for row in holder.manifest["steps"]
        )
    finally:
        os.close(anchor.fd)
