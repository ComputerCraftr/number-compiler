"""Controls for retirement of sealed development test output."""

import hashlib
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
