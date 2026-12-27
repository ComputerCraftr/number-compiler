"""Native quality shards join only when their complete evidence agrees."""

import hashlib
import json
from pathlib import Path
from types import SimpleNamespace

import pytest

from devtools.checks import native_quality_stages as stages


def _receipts(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> list[Path]:
    source = {
        "git_commit": "a",
        "git_tree": "b",
        "git_object_format": "sha1",
        "git_dirty": False,
    }

    def source_for_root(root: Path) -> SimpleNamespace:
        return SimpleNamespace(as_dict=lambda: source)

    monkeypatch.setattr(stages, "git_source", source_for_root)
    tool = tmp_path / "clang"
    tool.write_bytes(b"tool")
    tool.chmod(0o755)
    tools = {str(tool): hashlib.sha256(b"tool").hexdigest()}
    plan: list[tuple[str, list[str]]] = [
        (f"job-{index}", [str(tool), str(index)]) for index in range(16)
    ]
    plan_hash = hashlib.sha256(json.dumps(plan).encode()).hexdigest()
    directories: list[Path] = []
    for index in range(stages.SHARDS):
        directory = tmp_path / str(index)
        worker = directory / "native-quality-workers"
        worker.mkdir(parents=True)
        (directory / "manifest.json").write_text(
            json.dumps(
                {
                    "outcome": "completed",
                    "finished_at": "now",
                    "git_source_before": source,
                    "git_source_after": source,
                    "command": [
                        "python",
                        "-m",
                        "devtools.checks.native_reverse_quality",
                        "--shard-index",
                        str(index),
                        "--shard-count",
                        str(stages.SHARDS),
                        "--output-dir",
                        str(directory),
                    ],
                }
            )
        )
        jobs = [entry[0] for entry in plan[index :: stages.SHARDS]]
        (worker / "plan.json").write_text(json.dumps(plan))
        (worker / "shard.json").write_text(
            json.dumps(
                {
                    "index": index,
                    "count": stages.SHARDS,
                    "plan_sha256": plan_hash,
                    "jobs": jobs,
                    "tool_sha256": tools,
                    "formatter": str(tool),
                }
            )
        )
        (worker / "outcomes.json").write_text(
            json.dumps([{"name": job, "returncode": 0} for job in jobs])
        )
        for job in jobs:
            (worker / job).mkdir()
            (worker / job / "stdout.log").write_text("")
        directories.append(directory)
    return directories


def test_complete_native_shard_receipts_join(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    directories = _receipts(tmp_path, monkeypatch)
    stages.verify_native_quality_shards(tmp_path, directories)


@pytest.mark.parametrize(
    "mutation", ("missing", "truncated", "duplicate", "plan", "shard", "tool", "source")
)
def test_native_shard_join_refuses_invalid_evidence(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, mutation: str
) -> None:
    directories = _receipts(tmp_path, monkeypatch)
    worker = directories[0] / "native-quality-workers"
    if mutation == "missing":
        (worker / "outcomes.json").unlink()
    elif mutation == "truncated":
        (worker / "outcomes.json").write_text("[")
    elif mutation == "duplicate":
        path = worker / "outcomes.json"
        records = json.loads(path.read_text())
        records[1] = records[0]
        path.write_text(json.dumps(records))
    elif mutation == "plan":
        (worker / "plan.json").write_text("[]")
    elif mutation == "shard":
        path = worker / "shard.json"
        shard = json.loads(path.read_text())
        shard["index"] = 1
        path.write_text(json.dumps(shard))
    elif mutation == "tool":
        (tmp_path / "clang").write_bytes(b"changed")
    else:
        path = directories[0] / "manifest.json"
        manifest = json.loads(path.read_text())
        manifest["git_source_after"]["git_tree"] = "different"
        path.write_text(json.dumps(manifest))
    with pytest.raises((OSError, ValueError)):
        stages.verify_native_quality_shards(tmp_path, directories)


@pytest.mark.parametrize(
    "mutation",
    (None, "missing_marker", "wrong_digest", "incomplete", "unexpected_file"),
)
def test_native_shard_join_checks_explicit_empty_stream_receipt(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, mutation: str | None
) -> None:
    directories = _receipts(tmp_path, monkeypatch)
    worker = directories[0] / "native-quality-workers"
    outcomes = worker / "outcomes.json"
    records = json.loads(outcomes.read_text())
    name = records[0]["name"]
    log = worker / name / "stdout.log"
    log.unlink()
    records[0].update(
        output_bytes=0,
        log_sha256=hashlib.sha256(b"").hexdigest(),
        log_omitted=True,
        log_complete=True,
    )
    if mutation == "missing_marker":
        del records[0]["log_complete"]
    elif mutation == "wrong_digest":
        records[0]["log_sha256"] = "0" * 64
    elif mutation == "incomplete":
        records[0]["log_complete"] = False
    elif mutation == "unexpected_file":
        log.write_text("unexpected")
    outcomes.write_text(json.dumps(records))
    if mutation is None:
        stages.verify_native_quality_shards(tmp_path, directories)
    else:
        with pytest.raises(ValueError):
            stages.verify_native_quality_shards(tmp_path, directories)
