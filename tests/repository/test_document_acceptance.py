"""Only reviewed prose changes with unchanged external inputs can inherit lanes."""

from pathlib import Path

import pytest

from devtools.checks.document_acceptance import require_inputs
from devtools.checks.shard_candidates import archive_only_change, document_change
from tests.support.git_repositories import commit_fixture, git


def test_sprint_allowlist_is_distinct_from_worker_eligibility(tmp_path: Path) -> None:
    guide = tmp_path / "docs/development.md"
    guide.parent.mkdir()
    guide.write_text("original")
    commit_fixture(tmp_path)
    old = git(tmp_path, "rev-parse", "HEAD")
    guide.write_text("corrected")
    topic = tmp_path / "docs/sprints/week-of-2026-12-20/release.md"
    topic.parent.mkdir(parents=True)
    topic.write_text("update")
    git(tmp_path, "add", ".")
    git(
        tmp_path,
        "-c",
        "user.name=Test",
        "-c",
        "user.email=test@example.invalid",
        "commit",
        "-qm",
        "sprint",
    )
    new = git(tmp_path, "rev-parse", "HEAD")
    assert document_change(tmp_path, old, new)
    assert not archive_only_change(tmp_path, old, new)
    for name in (
        "proofs/Root.thy",
        "src/test.py",
        "devtools/checks/release.py",
        "docs/new.md",
        "docs/sprints/week-of-2026-12-20/run.py",
    ):
        path = tmp_path / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("new")
        git(tmp_path, "add", ".")
        git(
            tmp_path,
            "-c",
            "user.name=Test",
            "-c",
            "user.email=test@example.invalid",
            "commit",
            "-qm",
            "changed input",
        )
        revised = git(tmp_path, "rev-parse", "HEAD")
        assert not document_change(tmp_path, new, revised)
        new = revised


def test_input_changes_are_named_and_missing_bindings_refuse() -> None:
    expected = {"environment": "a", "node": "b"}
    require_inputs(expected, dict(expected))
    with pytest.raises(ValueError, match="environment, node"):
        require_inputs(expected, {"environment": "c"})
    with pytest.raises(ValueError, match="unavailable"):
        require_inputs(None, expected)


def test_selector_finds_original_beyond_sixteen_inherited_runs(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import json
    import os
    from unittest.mock import Mock

    from devtools.checks import release_lane_evidence, shard_reuse_inputs
    from devtools.checks.shard_candidates import original_candidate

    origins = tmp_path / "origins"
    origins.mkdir()
    runs = tmp_path / "runs"
    monkeypatch.setattr(
        release_lane_evidence, "origin_store", Mock(return_value=origins)
    )
    monkeypatch.setattr(release_lane_evidence, "run_store", Mock(return_value=runs))
    monkeypatch.setattr(
        shard_reuse_inputs, "same_committed_tree", Mock(return_value=True)
    )
    for index in range(18):
        name = f"detached-{index:032x}-evidence"
        origin = origins / (name + ".json")
        origin.write_text(
            json.dumps(
                {
                    "lane": "python",
                    "run_directory": name,
                    "source": {"git_commit": "a" * 40},
                }
            )
        )
        os.utime(origin, (index + 1, index + 1))
        bounded = runs / name / "bounded"
        bounded.mkdir(parents=True)
        (bounded / "release-seal.json").write_text(
            json.dumps({"shard_inputs_schema": 1, "reuse_edges": [{}] if index else []})
        )
    first = "detached-" + "0" * 32 + "-evidence"
    assert original_candidate(tmp_path) == (runs / first,)
    (origins / (first + ".json")).unlink()
    assert not original_candidate(tmp_path)
