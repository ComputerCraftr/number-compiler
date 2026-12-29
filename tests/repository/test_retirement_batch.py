"""Controls for retirement of sealed development test output."""

import hashlib
import json
from pathlib import Path

import pytest

from devtools.maintenance import retirement_batch as batch


@pytest.mark.parametrize("fault", ["clean", "held", "replace", "interrupt"])
def test_compact_receipt(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, fault: str
) -> None:
    root = tmp_path / "root"
    group = root / "history"
    group.mkdir(parents=True)
    paths = {group / x: hashlib.sha256(x.encode()).hexdigest() for x in ("a", "b")}
    for p in paths:
        p.write_text(p.name)

    def select(_: Path) -> tuple[dict[str, object], dict[Path, str]]:
        return {"source": "test"}, paths

    def refs(_: set[Path]) -> set[Path]:
        return set(paths) if fault == "held" else set()

    def inactive(_: Path, *, held_directory: tuple[int, Path]) -> tuple[str, ...]:
        return ()

    monkeypatch.setattr(batch, "paths_in_use", inactive)
    receipt = tmp_path / "test.json"
    plan = batch.retire(root, receipt, select, [group], refs)
    with pytest.raises(ValueError, match="wrong review"):
        batch.retire(root, receipt, select, [group], refs, apply="wrong")
    if fault == "replace":
        (group / "b").write_text("changed")
        with pytest.raises(ValueError, match="identity"):
            batch.retire(root, receipt, select, [group], refs, apply=plan["digest"])
        assert (group / "b").read_text() == "changed" and not receipt.exists()
        return
    if fault == "interrupt":
        import os

        unlink = os.unlink

        def interrupted(name: str, *, dir_fd: int) -> None:
            unlink(name, dir_fd=dir_fd)
            raise InterruptedError

        with monkeypatch.context() as patch:
            patch.setattr(os, "unlink", interrupted)
            with pytest.raises(InterruptedError):
                batch.retire(root, receipt, select, [group], refs, apply=plan["digest"])
    result = batch.retire(root, receipt, select, [group], refs, apply=plan["digest"])
    assert (
        result["files"] == (0 if fault == "held" else 2)
        and not result["valid_acceptance"]
    )
    assert (
        all(p.exists() == (fault == "held") for p in paths)
        and not receipt.with_suffix(".intent").exists()
    )


def test_report_reference_and_ancestor_link(tmp_path: Path) -> None:
    from devtools.maintenance.historical_reports import report_references

    repo = tmp_path / "repo"
    (repo / "results").mkdir(parents=True)
    evidence = tmp_path / "number-compiler-local-evidence"
    evidence.mkdir()
    archive = tmp_path / "number-compiler-run-archive"
    unit = archive / "quality-123456789" / "unit-native"
    unit.mkdir(parents=True)
    report = unit / "unit.xml"
    report.write_text("original")
    targets = {report}
    intent = evidence / "review.intent"
    intent.write_text(str(report))
    assert report_references(repo, targets, intent) == set()
    alias = evidence / "directory"
    alias.symlink_to(unit.parent)
    assert report_references(repo, targets, intent) == targets
    alias.unlink()
    (evidence / "consumer.json").write_text(str(report))
    assert report_references(repo, targets, intent) == targets


def test_interrupted_batch_cannot_change_historical_review(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import os

    root = tmp_path / "root"
    group = root / "history"
    group.mkdir(parents=True)
    target = group / "a"
    target.write_text("a")
    targets = {target: hashlib.sha256(b"a").hexdigest()}

    def select(_group: Path) -> tuple[dict[str, object], dict[Path, str]]:
        return {"source": "test"}, targets

    def references(_targets: set[Path]) -> set[Path]:
        return set()

    def inactive(_scope: Path, *, held_directory: tuple[int, Path]) -> tuple[str, ...]:
        return ()

    monkeypatch.setattr(batch, "paths_in_use", inactive)
    receipt = tmp_path / "review.json"
    plan = batch.retire(root, receipt, select, [group], references)
    unlink = os.unlink

    def interrupted(name: str, *, dir_fd: int) -> None:
        unlink(name, dir_fd=dir_fd)
        raise InterruptedError

    with monkeypatch.context() as patch:
        patch.setattr(os, "unlink", interrupted)
        with pytest.raises(InterruptedError):
            batch.retire(
                root,
                receipt,
                select,
                [group],
                references,
                apply=plan["digest"],
                review={"ledger": "first"},
            )
    with pytest.raises(ValueError, match="wrong checkpoint"):
        batch.retire(
            root,
            receipt,
            select,
            [group],
            references,
            apply=plan["digest"],
            review={"ledger": "other"},
        )
    result = batch.retire(
        root,
        receipt,
        select,
        [group],
        references,
        apply=plan["digest"],
        review={"ledger": "first"},
    )
    assert result["review"] == {"ledger": "first"}


def test_report_historical_authority_is_exact_and_not_live(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from devtools.maintenance import historical_reports as reports

    repo = tmp_path / "repo"
    (repo / "results").mkdir(parents=True)
    evidence = tmp_path / "number-compiler-local-evidence"
    evidence.mkdir()
    archive = tmp_path / "number-compiler-run-archive"
    lane = archive / "retired/scanner-acceptance/quality-123456789/unit-native"
    lane.mkdir(parents=True)
    report = lane / "unit.xml"
    report.write_text("report")
    old = evidence / "prior.json"
    old.write_text(
        json.dumps(
            {
                "schema": 1,
                "status": "completed",
                "valid_acceptance": False,
                "path": str(report),
            }
        )
    )
    timeout = archive / "retired/scanner-acceptance/timeout/unit-native"
    timeout.mkdir(parents=True)
    source = {"git_commit": "a" * 40, "git_tree": "b" * 40, "git_dirty": False}
    step = {
        "name": "unit",
        "outcome": "timeout",
        "cleanup_confirmed": True,
        "git_source_before": source,
        "git_source_after": source,
        "git_revision_stable": True,
        "git_state_stable_for_mode": True,
        "path": str(report),
    }
    manifest = {
        "git_source_before": source,
        "git_source_after": source,
        "git_identity_unchanged": True,
        "outcome": "failed",
        "evidence_mode": "development",
        "cacheable": False,
        "reusable": False,
        "acceptance_verified": False,
        "durable_receipts": False,
        "finished_at": "done",
        "steps": [step],
    }
    (timeout / "manifest.json").write_text(json.dumps(manifest))
    (timeout / "unit.json").write_text(json.dumps(step))

    def digest(p: Path) -> str:
        return hashlib.sha256(p.read_bytes()).hexdigest()

    reviewed = {old.name: digest(old)}

    def fake_git(_root: Path, *_args: str) -> str:
        return "b" * 40

    def inactive(_path: Path) -> tuple[str, ...]:
        return ()

    def active(_path: Path) -> tuple[str, ...]:
        return ("unit.json",)

    monkeypatch.setattr(reports, "git", fake_git)
    monkeypatch.setattr(reports, "paths_in_use", inactive)
    invalid_inputs: tuple[object, ...] = ({3: "a" * 64}, {"prior.json": 3}, [])
    for invalid in invalid_inputs:
        with pytest.raises(ValueError, match="historical receipt entr"):
            reports.historical_reference_authority(
                repo,
                invalid,
                timeout,
                digest(timeout / "manifest.json"),
                digest(timeout / "unit.json"),
            )
    authority = reports.historical_reference_authority(
        repo,
        reviewed,
        timeout,
        digest(timeout / "manifest.json"),
        digest(timeout / "unit.json"),
    )
    intent = evidence / "review.intent"
    intent.write_text("")
    assert reports.report_references(repo, {report}, intent, authority) == set()
    old.write_text(old.read_text() + " ")
    assert reports.report_references(repo, {report}, intent, authority) == {report}
    old.unlink()
    consumer = repo / "results/live.json"
    consumer.write_text(str(report))
    assert reports.report_references(repo, {report}, intent, authority) == {report}
    consumer.unlink()
    alias = evidence / "alias"
    alias.symlink_to(lane)
    assert reports.report_references(repo, {report}, intent, authority) == {report}
    monkeypatch.setattr(reports, "paths_in_use", active)
    with pytest.raises(ValueError, match="active process"):
        reports.historical_reference_authority(
            repo,
            reviewed,
            timeout,
            digest(timeout / "manifest.json"),
            digest(timeout / "unit.json"),
        )
    monkeypatch.setattr(reports, "paths_in_use", inactive)
    step["cleanup_confirmed"] = False
    (timeout / "unit.json").write_text(json.dumps(step))
    with pytest.raises(ValueError, match="not an inactive"):
        reports.historical_reference_authority(
            repo,
            reviewed,
            timeout,
            digest(timeout / "manifest.json"),
            digest(timeout / "unit.json"),
        )
