"""Check that diagnostic scopes do not bypass release ownership."""

import sys
from contextlib import nullcontext
from pathlib import Path
from unittest.mock import patch

import pytest

from devtools.checks import comma_stages, release
from devtools.runs import EvidenceRun


@pytest.mark.parametrize(
    ("stage", "audit_passes", "proof_passes", "export_matches", "actions"),
    (
        ("source", True, True, True, ("proofs",)),
        ("installed", True, True, True, ("installed",)),
        ("kernel", False, True, True, ("audit",)),
        ("export", False, True, True, ("audit",)),
        ("export", True, False, True, ("audit", "proofs")),
        ("kernel", True, True, True, ("audit", "proofs")),
        ("export", True, True, True, ("audit", "proofs", "export")),
        ("release", False, True, True, ("audit",)),
        ("release", True, False, True, ("audit", "proofs")),
        ("release", True, True, False, ("audit", "proofs", "export")),
        ("release", True, True, True, ("audit", "proofs", "export", "installed")),
    ),
)
def test_stage_routes(
    stage: comma_stages.Stage,
    audit_passes: bool,
    proof_passes: bool,
    export_matches: bool,
    actions: tuple[str, ...],
    tmp_path: Path,
) -> None:
    calls: list[str] = []

    def execute(
        _run: EvidenceRun,
        name: str,
        command: tuple[str, ...],
        *,
        acceptance: bool,
    ) -> bool:
        if name == "comma-release-source-audit":
            calls.append("audit")
            assert "--require-comma-release-owner" in command
            assert acceptance
            return audit_passes
        calls.append("installed")
        assert name == "comma-installed"
        assert acceptance is (stage == "release")
        if stage == "release":
            pos = command.index("--source-cycle-native-export")
            assert Path(command[pos + 1]) == _run.path / "comma-native-export"
        else:
            assert "--source-cycle-native-export" not in command
        return True

    def proofs(*_args: object, **_kwargs: object) -> bool:
        calls.append("proofs")
        return proof_passes

    def export(*_args: object, **_kwargs: object) -> bool:
        calls.append("export")
        return export_matches

    with (
        EvidenceRun(output_dir=tmp_path / stage) as run,
        patch.object(comma_stages, "execute", side_effect=execute),
        patch.object(comma_stages, "proofs", side_effect=proofs) as builds,
        patch.object(comma_stages, "comma_release_export", side_effect=export),
    ):
        assert comma_stages.check_stage(run, stage, "isabelle") is (
            audit_passes and proof_passes and export_matches
        )
    assert tuple(calls) == actions
    if stage == "source":
        builds.assert_called_once_with(
            run, "isabelle", ("Comma_Symbolic_Source_Live_Cycle_Assembly",)
        )
    elif "proofs" in actions:
        builds.assert_called_once_with(
            run, "isabelle", ("Comma_Source_Cycle_Release",), acceptance=True
        )


@pytest.mark.parametrize("stage", ("kernel", "release"))
def test_successful_comma_stage_records_scoped_evidence(
    stage: str, monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    monkeypatch.setattr(sys, "argv", ["release", "--comma-stage", stage])
    root = Path.cwd()
    with (
        patch.object(release, "repository_root", return_value=root),
        patch.object(
            release, "acceptance_checkout", return_value=nullcontext(tmp_path)
        ),
        patch.object(release, "EvidenceRun") as evidence,
        patch.object(comma_stages, "check_stage", return_value=True) as check,
    ):
        run = evidence.return_value.__enter__.return_value
        run.manifest = {"outcome": "completed"}
        assert release.main() == 0
        check.assert_called_once()
        run.mark_acceptance_complete.assert_not_called()
