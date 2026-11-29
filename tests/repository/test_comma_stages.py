"""Check that diagnostic scopes do not bypass release ownership."""

import sys
from contextlib import nullcontext
from pathlib import Path
from unittest.mock import patch

import pytest

from devtools.checks import comma_stages, release
from devtools.runs import EvidenceRun


@pytest.mark.parametrize(
    ("stage", "audit_passes", "proof_passes", "actions"),
    (
        ("source", True, True, ("proofs",)),
        ("installed", True, True, ("execute",)),
        ("kernel", False, True, ("execute",)),
        ("export", False, True, ("execute",)),
        ("export", True, False, ("execute", "proofs")),
        ("kernel", True, True, ("execute", "proofs")),
        ("export", True, True, ("execute", "proofs", "comma_release_export")),
    ),
)
def test_stage_routes(
    stage: comma_stages.Stage,
    audit_passes: bool,
    proof_passes: bool,
    actions: tuple[str, ...],
    tmp_path: Path,
) -> None:
    calls: list[str] = []

    def execute(*_args: object, **_kwargs: object) -> bool:
        calls.append("execute")
        return audit_passes

    def proofs(*_args: object, **_kwargs: object) -> bool:
        calls.append("proofs")
        return proof_passes

    def export(*_args: object, **_kwargs: object) -> bool:
        calls.append("comma_release_export")
        return True

    with (
        EvidenceRun(output_dir=tmp_path / stage) as run,
        patch.object(comma_stages, "execute", side_effect=execute) as commands,
        patch.object(comma_stages, "proofs", side_effect=proofs) as builds,
        patch.object(comma_stages, "comma_release_export", side_effect=export),
    ):
        assert comma_stages.check_stage(run, stage, "isabelle") is (
            audit_passes and proof_passes
        )
    assert tuple(calls) == actions
    if stage == "source":
        builds.assert_called_once_with(
            run, "isabelle", ("Comma_Source_Clock_Partition",)
        )
    if stage in ("kernel", "export"):
        command_call = commands.call_args
        assert command_call is not None
        assert "--require-comma-release-owner" in command_call.args[2]


def test_successful_kernel_stage_is_not_release_acceptance(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    monkeypatch.setattr(sys, "argv", ["release", "--comma-stage", "kernel"])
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
