from __future__ import annotations

import base64
import csv
import hashlib
import json
import os
import subprocess
from pathlib import Path

import pytest

from devtools.maintenance import historical_venv_staging as owner


def _git(repo: Path, *args: str) -> str:
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


def _json(path: Path, data: object) -> None:
    path.write_text(json.dumps(data), encoding="utf-8")


def _distribution(site: Path, name: str) -> None:
    dist = site / f"{name}-1.dist-info"
    dist.mkdir(parents=True)
    metadata = f"Name: {name}\nVersion: 1\n\n".encode()
    (dist / "METADATA").write_bytes(metadata)
    digest = (
        base64.urlsafe_b64encode(hashlib.sha256(metadata).digest()).decode().rstrip("=")
    )
    with (dist / "RECORD").open("w", newline="", encoding="utf-8") as stream:
        csv.writer(stream).writerows(
            [
                [f"{dist.name}/METADATA", f"sha256={digest}", str(len(metadata))],
                [f"{dist.name}/RECORD", "", ""],
            ]
        )


def test_failed_venv_review_and_refusals(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    repo = tmp_path.resolve()
    _git(repo, "init", "-q")
    _git(repo, "config", "user.email", "test@example.test")
    _git(repo, "config", "user.name", "test")
    (repo / "pyproject.toml").write_text("[build-system]\n", encoding="utf-8")
    _git(repo, "add", "pyproject.toml")
    _git(repo, "commit", "-qm", "source")
    source = _git(repo, "rev-parse", "HEAD")
    tree = _git(repo, "rev-parse", "HEAD^{tree}")
    _git(repo, "update-ref", "refs/retention/source/" + source, source)
    _git(repo, "commit", "--allow-empty", "-qm", "current")
    _git(repo, "update-ref", "refs/remotes/origin/main", "HEAD")
    run = repo / "results/runs" / f"number-compiler-python-{source[:8]}-abcdefgh"
    package = run / "package-pure/checks/package_release"
    scope = package / "installed"
    stage = scope / "environment"
    site = stage / "lib/python3.14/site-packages"
    for name in ("pip", "number_compiler"):
        _distribution(site, name)
    (stage / "include").mkdir()
    binary = stage / "bin"
    binary.mkdir()
    for name in ("python", "python3", "𝜋thon"):
        (binary / name).symlink_to("python3.14")
    (binary / "python3.14").symlink_to("/tmp/unavailable-314/bin/python3.14")
    (stage / ".gitignore").write_bytes(
        b"# Created by venv; see https://docs.python.org/3/library/venv.html\n*\n"
    )
    (stage / "pyvenv.cfg").write_text(
        f"home = /tmp/unavailable-314/bin\nversion = 3.14.10\ninclude-system-site-packages = false\nexecutable = /tmp/unavailable-314/bin/python3.14\ncommand = python -m venv {stage}\n",
        encoding="utf-8",
    )

    def no_templates(_stage: Path) -> dict[Path, str]:
        return {}

    monkeypatch.setattr(owner, "verified_templates", no_templates)
    identity = {"git_commit": source, "git_tree": tree, "git_dirty": False}
    _json(
        run / "manifest.json",
        {
            "git_source_before": identity,
            "git_source_after": identity,
            "git_identity_unchanged": True,
            "outcome": "failed",
            "reusable": False,
            "cacheable": False,
            "acceptance_verified": False,
            "source_root": str(
                repo / "number-compiler-acceptance-dead" / f"worktree-{source[:12]}"
            ),
            "tool_versions": {"python": "3.14.10"},
        },
    )
    _json(
        run / "package-pure.json",
        {
            "outcome": "completed",
            "child_returncode": 0,
            "cleanup_confirmed": True,
            "git_source_before": identity,
            "git_source_after": identity,
        },
    )
    wheel = package / "number_compiler-1-py3-none-any.whl"
    wheel.write_bytes(b"historical wheel")
    _json(
        package / "verification.json",
        {
            "wheel": wheel.name,
            "wheel_sha256": hashlib.sha256(wheel.read_bytes()).hexdigest(),
            "installed_python": str(binary / "python"),
        },
    )
    result = owner.review(repo, scope, stage)
    assert result["valid_acceptance"] is False and result["entries"] > 0
    assert result["identity"] == [stage.stat().st_dev, stage.stat().st_ino]
    assert result["digest"] == owner.review(repo, scope, stage)["digest"]
    extra = stage / "unexpected"
    extra.write_text("unrelated", encoding="utf-8")
    with pytest.raises(ValueError, match="unrelated"):
        owner.review(repo, scope, stage)
    extra.unlink()
    (binary / "𝜋thon").unlink()
    (binary / "𝜋thon").symlink_to("python")
    with pytest.raises(ValueError, match="nonstandard"):
        owner.review(repo, scope, stage)
    (binary / "𝜋thon").unlink()
    (binary / "𝜋thon").symlink_to("python3.14")
    wheel.write_bytes(b"changed")
    with pytest.raises(ValueError, match="wheel digest"):
        owner.review(repo, scope, stage)


@pytest.mark.parametrize(
    "fault", ["clean", "active", "alias", "reference", "changed", "interrupted"]
)
def test_venv_directory_journal(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, fault: str
) -> None:
    from devtools.maintenance import historical_package_staging as journal

    tmp_path = tmp_path.resolve()
    repo = tmp_path / "repo"
    scope = repo / "results/runs/example/package-pure/checks/package_release/installed"
    target = scope / "environment"
    target.mkdir(parents=True)
    (tmp_path / "number-compiler-run-archive").mkdir()
    evidence = tmp_path / "number-compiler-local-evidence"
    evidence.mkdir()
    receipt = evidence / "venv-review.json"
    artifact = target / "data"
    artifact.write_bytes(b"test")

    def review(
        _repo: Path, _scope: Path, directory: Path, kind: str
    ) -> dict[str, object]:
        assert kind == "venv" and directory == target
        if artifact.read_bytes() != b"test":
            raise ValueError("changed")
        info = directory.stat()
        return {
            "identity": [info.st_dev, info.st_ino],
            "allocated": 4096,
            "logical": 4,
            "entries": 2,
            "manifest_sha256": "m",
            "package_receipt_sha256": "p",
            "verification_sha256": "v",
        }

    def usage(_scope: Path, *, held_directory: tuple[int, Path]) -> tuple[str, ...]:
        return ("environment/data",) if fault == "active" else ()

    monkeypatch.setattr(journal, "review_target", review)
    monkeypatch.setattr(journal, "paths_in_use", usage)
    plan = journal.run_batch(repo, scope, receipt, kind="venv")
    if fault == "alias":
        (repo / "results/alias").symlink_to(target)
    if fault == "reference":
        (repo / "results/reference").write_text(
            str(target / "bin/python"), encoding="utf-8"
        )
    if fault == "changed":
        artifact.write_bytes(b"modified")
    if fault == "interrupted":
        original_fsync = os.fsync

        def interrupt(fd: int) -> None:
            original_fsync(fd)
            if not target.exists():
                raise InterruptedError

        with monkeypatch.context() as patch:
            patch.setattr(os, "fsync", interrupt)
            with pytest.raises(InterruptedError):
                journal.run_batch(repo, scope, receipt, plan["digest"], kind="venv")
    result = journal.run_batch(repo, scope, receipt, plan["digest"], kind="venv")
    held = fault not in ("clean", "interrupted")
    assert target.exists() == held
    assert ("environment" in result["held"]) == held
    assert result["valid_acceptance"] is False


@pytest.mark.parametrize(
    "fault", ["clean", "active", "alias", "reference", "changed", "interrupted"]
)
def test_grouped_venv_journal(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, fault: str
) -> None:
    from devtools.maintenance import historical_package_staging as journal

    tmp_path = tmp_path.resolve()
    repo = tmp_path / "repo"
    scope = repo / "results/runs"
    evidence = tmp_path / "number-compiler-local-evidence"
    evidence.mkdir()
    (tmp_path / "number-compiler-run-archive").mkdir()
    targets: list[Path] = []
    for seed in ("11111111", "22222222", "33333333"):
        for kind in ("native", "pure"):
            target = (
                scope
                / f"number-compiler-python-{seed}-abcdefgh"
                / f"package-{kind}/checks/package_release/installed/environment"
            )
            target.mkdir(parents=True)
            (target / "data").write_bytes(b"test")
            targets.append(target)
    receipt = evidence / "review.json"

    def review(
        _repo: Path, installed: Path, directory: Path, kind: str
    ) -> dict[str, object]:
        assert kind == "venv" and directory.parent == installed
        if (directory / "data").read_bytes() != b"test":
            raise ValueError("changed")
        info = directory.stat()
        return {
            "identity": [info.st_dev, info.st_ino],
            "allocated": 4096,
            "logical": 4,
            "entries": 2,
            "manifest_sha256": "m",
            "package_receipt_sha256": "p",
            "verification_sha256": "v",
        }

    def usage(_scope: Path, *, held_directory: tuple[int, Path]) -> tuple[str, ...]:
        return (
            (str(targets[0].relative_to(scope) / "data"),) if fault == "active" else ()
        )

    monkeypatch.setattr(journal, "review_target", review)
    monkeypatch.setattr(journal, "paths_in_use", usage)
    plan = journal.run_batch(repo, scope, receipt, kind="venv-group")
    assert plan["candidates"] == 6
    if fault == "alias":
        (repo / "results/alias").symlink_to(targets[0])
    if fault == "reference":
        (repo / "results/reference").write_text(
            str(targets[0] / "bin/python"), encoding="utf-8"
        )
    if fault == "changed":
        (targets[0] / "data").write_bytes(b"modified")
    if fault == "interrupted":
        original_fsync = os.fsync

        def interrupt(fd: int) -> None:
            original_fsync(fd)
            if not targets[0].exists():
                raise InterruptedError

        with monkeypatch.context() as patch:
            patch.setattr(os, "fsync", interrupt)
            with pytest.raises(InterruptedError):
                journal.run_batch(
                    repo, scope, receipt, plan["digest"], kind="venv-group"
                )
    result = journal.run_batch(repo, scope, receipt, plan["digest"], kind="venv-group")
    expected = 0 if fault in ("clean", "interrupted") else 1
    assert sum(path.exists() for path in targets) == expected
    assert len(result["held"]) == expected
    assert result["valid_acceptance"] is False


def test_historical_venv_record_shapes(tmp_path: Path) -> None:
    from devtools.maintenance.historical_package_staging import historical_venv_records

    root = tmp_path.resolve()
    repo = root / "repo"
    run = repo / "results/runs/number-compiler-python-11111111-abcdefgh"
    package = run / "package-pure"
    stage = package / "checks/package_release/installed/environment"
    stage.mkdir(parents=True)
    source = {"git_commit": "a" * 40, "git_tree": "b" * 40, "git_dirty": False}
    verification = {"installed_python": str(stage / "bin/python")}
    _json(stage.parents[1] / "verification.json", verification)
    stdout = package / "stdout.log"
    out_bytes = (json.dumps(verification) + "\n").encode()
    stdout.write_bytes(out_bytes)
    combined = run / "package-pure.log"
    combined.write_bytes(b"completed output\n" + out_bytes)
    survey = (
        root
        / "number-compiler-run-archive/results/evidence-cleanup-review/payload-survey-1798374866.json"
    )
    survey.parent.mkdir(parents=True)
    row = {
        "target": str(stage.relative_to(repo))
        + "/lib/python3.14/site-packages/number_compiler",
        "historical": True,
        "root": False,
        "wheel_ok": True,
        "git": source,
    }
    _json(survey, [row])
    auth = {"source": source}
    assert set(historical_venv_records(repo, stage, auth)) == {
        str(stdout),
        str(combined),
        str(survey),
    }
    combined.write_bytes(("unexpected " + str(stage) + "\n").encode() + out_bytes)
    assert set(historical_venv_records(repo, stage, auth)) == {str(survey)}
    row["unexpected_reference"] = str(stage.relative_to(repo) / "bin/python")
    _json(survey, [row])
    assert historical_venv_records(repo, stage, auth) == {}


def test_grouped_reference_bound_record(tmp_path: Path) -> None:
    from devtools.maintenance.historical_package_staging import grouped_venv_references

    root = tmp_path.resolve()
    repo = root / "repo"
    scope = repo / "results/runs"
    key = "number-compiler-python-11111111-abcdefgh/package-pure/checks/package_release/installed/environment"
    target = scope / key
    target.mkdir(parents=True)
    (root / "number-compiler-run-archive").mkdir()
    evidence = root / "number-compiler-local-evidence"
    evidence.mkdir()
    record = repo / "results/historical.json"
    record.write_text(str(target), encoding="utf-8")
    digest = hashlib.sha256(record.read_bytes()).hexdigest()
    plans = {
        key: {
            "manifest_sha256": "m",
            "package_receipt_sha256": "p",
            "verification_sha256": "v",
            "historical_records": {str(record): digest},
        }
    }
    assert grouped_venv_references(repo, scope, plans, evidence / "intent") == set()
    record.write_text(str(target) + " modified", encoding="utf-8")
    assert grouped_venv_references(repo, scope, plans, evidence / "intent") == {key}
