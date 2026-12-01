"""Check that diagnostic scopes do not bypass release ownership."""

import sys
from collections.abc import Mapping
from contextlib import nullcontext
from pathlib import Path
from unittest.mock import patch

import pytest

from devtools.checks import comma_stages, release
from devtools.checks.isabelle_syntax import Session, session_dependency_closure
from devtools.runs import EvidenceRun

_PACKED_BAND = "Comma_Packed_Entry_Band"
_CYCLE_ROOT = "Comma_Source_Cycle_Release"
_ENTRY_ROOT = "Comma_Source_Entry_Release"


def test_packed_entry_build_covers_both_release_roots(
    repository_sessions: Mapping[str, Session],
) -> None:
    sessions = tuple(repository_sessions.values())
    reached = session_dependency_closure(sessions, (_PACKED_BAND,))
    assert {_ENTRY_ROOT, _CYCLE_ROOT} <= set(reached)
    assert _CYCLE_ROOT in session_dependency_closure(sessions, (_ENTRY_ROOT,))
    assert not any(
        session.startswith(("Comma_Bounded_Decade_Regression", "Comma_Symbolic_B32_"))
        for session in reached
    )


@pytest.mark.parametrize(
    ("stage", "failed_action", "actions"),
    (
        pytest.param("source", None, ("proofs",), id="source-only"),
        pytest.param("installed", None, ("installed",), id="installed-only"),
        pytest.param("kernel", None, ("audit", "proofs"), id="kernel-only"),
        pytest.param("export", None, ("audit", "proofs", "export"), id="export-only"),
        pytest.param(
            "release", None, ("audit", "proofs", "export", "installed"), id="release"
        ),
        pytest.param("release", "audit", ("audit",), id="failed-owner-audit"),
        pytest.param("release", "proofs", ("audit", "proofs"), id="failed-build"),
        pytest.param(
            "release", "export", ("audit", "proofs", "export"), id="failed-export"
        ),
        pytest.param(
            "release",
            "installed",
            ("audit", "proofs", "export", "installed"),
            id="failed-installed-verification",
        ),
    ),
)
def test_stage_routes(
    stage: comma_stages.Stage,
    failed_action: str | None,
    actions: tuple[str, ...],
    tmp_path: Path,
) -> None:
    calls: list[str] = []

    def execute(
        checked_run: EvidenceRun,
        name: str,
        command: tuple[str, ...],
        *,
        acceptance: bool,
    ) -> bool:
        if name == "comma-release-source-audit":
            calls.append("audit")
            assert "--require-comma-release-owner" in command
            assert acceptance
            return failed_action != "audit"
        calls.append("installed")
        assert name == "comma-installed"
        assert command[1:3] == ("-m", "devtools.checks.package_release")
        output = command.index("--output-dir")
        assert Path(command[output + 1]) == checked_run.path / "wheel"
        assert acceptance is (stage == "release")
        if stage == "release":
            pos = command.index("--source-cycle-native-export")
            assert Path(command[pos + 1]) == checked_run.path / "comma-native-export"
        else:
            assert "--source-cycle-native-export" not in command
        return failed_action != "installed"

    def proofs(*_args: object, **_kwargs: object) -> bool:
        calls.append("proofs")
        return failed_action != "proofs"

    def export(*_args: object, **_kwargs: object) -> bool:
        calls.append("export")
        return failed_action != "export"

    with (
        EvidenceRun(output_dir=tmp_path / stage) as run,
        patch.object(comma_stages, "execute", side_effect=execute),
        patch.object(comma_stages, "proofs", side_effect=proofs) as builds,
        patch.object(
            comma_stages, "comma_release_export", side_effect=export
        ) as exports,
    ):
        assert comma_stages.check_stage(run, stage, "isabelle") is (
            failed_action is None
        )
    assert tuple(calls) == actions
    if stage == "source":
        builds.assert_called_once_with(
            run, "isabelle", ("Comma_Symbolic_Source_Live_Cycle_Assembly",)
        )
    elif "proofs" in actions:
        builds.assert_called_once_with(
            run, "isabelle", (_PACKED_BAND,), acceptance=True
        )
    if "export" in actions:
        exports.assert_called_once_with(run, "isabelle")


def test_successful_comma_release_records_only_scoped_evidence(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    monkeypatch.setattr(
        sys, "argv", ["release", "--comma-stage", "release", "--isabelle", "isabelle"]
    )
    root = Path.cwd()
    with (
        patch.object(release, "repository_root", return_value=root),
        patch.object(
            release, "acceptance_checkout", return_value=nullcontext(tmp_path)
        ) as checkout,
        patch.object(release, "EvidenceRun") as evidence,
        patch.object(comma_stages, "check_stage", return_value=True) as check,
    ):
        run = evidence.return_value.__enter__.return_value
        run.manifest = {"outcome": "completed"}
        assert release.main() == 0
        checkout.assert_called_once_with(root.resolve())
        check.assert_called_once_with(run, "release", "isabelle")
        run.record.assert_any_call(
            {"name": "comma-stage", "stage": "release", "outcome": "selected"}
        )
        run.mark_acceptance_complete.assert_not_called()
