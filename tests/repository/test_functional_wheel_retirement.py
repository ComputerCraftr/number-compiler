"""Check functional pure-wheel recovery binds its real build artifacts."""

import argparse
import base64
import csv
import hashlib
import io
import json
import os
import stat
import sys
import zipfile
from collections.abc import Callable
from pathlib import Path
from typing import cast

import pytest

from devtools.maintenance import functional_wheel_retirement as functional
from devtools.maintenance import installed_payload_retirement as retirement
from tests.repository.test_installed_payload_retirement import (
    historical_install as historical_install,
)


def _sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _write_wheel(
    path: Path, *, year: int = 2000, changed: str = "", bad_record: str = ""
) -> None:
    entries = {
        "number_compiler/__init__.py": b"value = 42\n",
        "number_compiler/kernels/comma.json": b'{"physical": true}\n',
        "fixture-0.1.dist-info/METADATA": b"Name: fixture\nVersion: 0.1\n",
    }
    if changed == "content":
        entries["number_compiler/__init__.py"] = b"value = 99\n"
    elif changed == "resource":
        entries["number_compiler/kernels/comma.json"] = b'{"physical": false}\n'
    elif changed == "metadata":
        entries["fixture-0.1.dist-info/METADATA"] = b"Name: fixture\nVersion: 0.2\n"
    record_name = "fixture-0.1.dist-info/RECORD"
    rows: list[list[str]] = []
    for name, data in entries.items():
        digest = (
            base64.urlsafe_b64encode(hashlib.sha256(data).digest())
            .rstrip(b"=")
            .decode()
        )
        rows.append([name, "sha256=" + digest, str(len(data))])
    rows.append([record_name, "", ""])
    if bad_record == "missing":
        rows.pop(0)
    elif bad_record == "duplicate":
        rows.append(rows[0])
    elif bad_record == "digest":
        rows[0][1] = "sha256=" + "A" * 43
    elif bad_record == "size":
        rows[0][2] = "999"
    elif bad_record == "self":
        rows[-1][1] = "sha256=" + "A" * 43
    elif bad_record == "extra":
        rows.append(["extra", "", ""])
    output = io.StringIO(newline="")
    csv.writer(output, lineterminator="\n").writerows(rows)
    entries[record_name] = output.getvalue().encode()
    with zipfile.ZipFile(path, "w") as archive:
        for name, data in entries.items():
            info = zipfile.ZipInfo(name, (year, 1, 1, 0, 0, 0))
            info.create_system = 3
            mode = (
                0o755
                if changed == "executable" and name.endswith("/__init__.py")
                else 0o644
            )
            info.external_attr = (stat.S_IFREG | mode) << 16
            archive.writestr(info, data)


def _recovery(
    historical_install: tuple[Path, Path, Path], tmp_path: Path
) -> tuple[Path, Path, Path, Path, Path, Path]:
    root, target, original = historical_install
    kernels = target / "kernels"
    kernels.mkdir()
    (kernels / "comma.json").write_bytes(b'{"physical": true}\n')
    _write_wheel(original)
    verification = original.parent / "verification.json"
    recorded = json.loads(verification.read_text())
    recorded["wheel_sha256"] = _sha(original)
    verification.write_text(json.dumps(recorded))
    prior = tmp_path / "installed-review.json"
    completed = tmp_path / "installed-completion.json"
    prior_data = retirement.plan(root, target, prior)
    retirement.apply(root, prior, completed)
    rebuilt = tmp_path / original.name
    _write_wheel(rebuilt, year=2001)
    assert _sha(original) != _sha(rebuilt)
    source = cast(dict[str, object], prior_data["source"])

    dependencies = {}
    artifacts = {}
    for name, version in (("pip", "3.2"), ("setuptools", "9.7")):
        artifact = tmp_path / f"{name}-{version}-py3-none-any.whl"
        with zipfile.ZipFile(artifact, "w") as archive:
            archive.writestr(
                f"{name}-{version}.dist-info/METADATA",
                f"Name: {name}\nVersion: {version}\n",
            )
            if name == "setuptools":
                archive.writestr(
                    "setuptools/_vendor/wheel-1.dist-info/METADATA",
                    "Name: wheel\nVersion: 1\n",
                )
        key = f"{name}-{version}"
        dependencies[key] = _sha(artifact)
        artifacts[key] = str(artifact)
    smoke = {"family": "3rev6", "index": 4, "value": "17"}
    smoke_path = tmp_path / "smoke.stdout"
    smoke_path.write_text(json.dumps(smoke) + "\n")
    python_path = Path(sys.executable).resolve()

    def command(args: list[str]) -> dict[str, object]:
        return {"argv": args, "result": 0, "stdout_sha256": "0" * 64}

    smoke_command = command(
        [
            "venv/bin/number-compiler",
            "3rev6",
            "--seed",
            "7",
            "--nth",
            "4",
            "--format",
            "json",
        ]
    )
    smoke_command["stdout_sha256"] = _sha(smoke_path)
    report = {
        "source": source["git_commit"],
        "tree": source["git_tree"],
        "original_sha256": _sha(original),
        "rebuilt_sha256": _sha(rebuilt),
        "python_sha256": _sha(python_path),
        "dependencies": dependencies,
        "dependency_artifacts": artifacts,
        "smoke": smoke,
        "smoke_stdout": str(smoke_path),
        "historical_manifest": _sha(
            root
            / "results"
            / str(prior_data["target"]).split("/package-pure/")[0]
            / "manifest.json"
        ),
        "retired": False,
        "acceptance": False,
        "members": 4,
        "differing_members": [],
        "byte_identical": False,
        "commands": [
            command([str(python_path), "-I", "-m", "venv", "venv"]),
            command(
                [
                    "venv/bin/python",
                    "-I",
                    "-m",
                    "pip",
                    "install",
                    "--no-index",
                    "--no-deps",
                    "pip-3.2-py3-none-any.whl",
                    "setuptools-9.7-py3-none-any.whl",
                ]
            ),
            command(
                [
                    "venv/bin/python",
                    "-I",
                    "-m",
                    "pip",
                    "wheel",
                    "--no-index",
                    "--no-deps",
                    "--no-build-isolation",
                    "-w",
                    "output",
                    "source",
                ]
            ),
            command(
                [
                    "venv/bin/python",
                    "-I",
                    "-m",
                    "pip",
                    "install",
                    "--no-index",
                    "--no-deps",
                    "output/fixture-py3-none-any.whl",
                ]
            ),
            smoke_command,
        ],
    }
    recovery = tmp_path / "rebuild.json"
    recovery.write_text(json.dumps(report))
    return root, original, rebuilt, recovery, prior, completed


def test_functional_wheel_plan_revalidates_rebuilt_before_retirement(
    historical_install: tuple[Path, Path, Path], tmp_path: Path
) -> None:
    root, original, rebuilt, recovery, prior, completed = _recovery(
        historical_install, tmp_path
    )
    receipt = tmp_path / "wheel-review.json"
    result = functional.plan(
        root,
        original,
        receipt,
        recovery=recovery,
        rebuilt=rebuilt,
        prior_review=prior,
        prior_completion=completed,
    )
    assert result["valid_acceptance"] is False
    assert result["exact_archive_equal"] is False
    assert result["member_count"] == 4
    report = json.loads(recovery.read_text())
    dependency = Path(report["dependency_artifacts"]["pip-3.2"])
    original_dependency = dependency.read_bytes()
    dependency.write_bytes(b"changed")
    with pytest.raises(ValueError, match="dependency artifact differs"):
        functional.apply(root, receipt, tmp_path / "dependency-refusal.json")
    assert original.is_file()
    dependency.write_bytes(original_dependency)
    smoke = Path(report["smoke_stdout"])
    original_smoke = smoke.read_bytes()
    smoke.write_bytes(b"changed")
    with pytest.raises(ValueError, match="smoke output digest differs"):
        functional.apply(root, receipt, tmp_path / "smoke-refusal.json")
    assert original.is_file()
    smoke.write_bytes(original_smoke)
    rebuilt.unlink()
    with pytest.raises(FileNotFoundError):
        functional.apply(root, receipt, tmp_path / "refused.json")
    assert original.is_file() and not (tmp_path / "refused.json").exists()


@pytest.mark.parametrize("changed", ("content", "resource", "metadata", "executable"))
def test_functional_wheel_requires_identical_members_and_bound_recipe(
    historical_install: tuple[Path, Path, Path], tmp_path: Path, changed: str
) -> None:
    root, original, rebuilt, recovery, prior, completed = _recovery(
        historical_install, tmp_path
    )
    report = json.loads(recovery.read_text())
    _write_wheel(rebuilt, year=2001, changed=changed)
    report["rebuilt_sha256"] = _sha(rebuilt)
    recovery.write_text(json.dumps(report))
    with pytest.raises(ValueError, match="member contents differ"):
        functional.snapshot(root, original, recovery, rebuilt, prior, completed)
    assert original.is_file()


def test_functional_wheel_rejects_unsafe_duplicate_archive(tmp_path: Path) -> None:
    archive = tmp_path / "bad.whl"
    with zipfile.ZipFile(archive, "w") as wheel:
        wheel.writestr("../escape", "bad")
    with pytest.raises(ValueError, match="unsafe"):
        functional.wheel_members(archive)


def _review_wheel(
    historical_install: tuple[Path, Path, Path], tmp_path: Path
) -> tuple[Path, Path, Path, Path, Path]:
    root, original, rebuilt, recovery, prior, completed = _recovery(
        historical_install, tmp_path
    )
    receipt = tmp_path / "wheel-review.json"
    functional.plan(
        root,
        original,
        receipt,
        recovery=recovery,
        rebuilt=rebuilt,
        prior_review=prior,
        prior_completion=completed,
    )
    return root, original, rebuilt, recovery, receipt


def test_functional_wheel_retirement_keeps_verified_rebuild(
    historical_install: tuple[Path, Path, Path], tmp_path: Path
) -> None:
    root, original, rebuilt, recovery, receipt = _review_wheel(
        historical_install, tmp_path
    )
    result = functional.apply(root, receipt, tmp_path / "wheel-completion.json")
    assert result["valid_acceptance"] is False
    assert result["exact_archive_equal"] is False
    assert not original.exists() and rebuilt.is_file() and recovery.is_file()


@pytest.mark.parametrize(
    "alteration",
    (
        "source",
        "recipe",
        "claimed_equality",
        "prior",
        "reusable",
        "digest_ref",
        "dependency_digest",
        "dependency_bytes",
        "dependency_identity",
        "smoke_bytes",
        "smoke_claim",
        "smoke_command",
    ),
)
def test_functional_wheel_refuses_unbound_provenance(
    historical_install: tuple[Path, Path, Path], tmp_path: Path, alteration: str
) -> None:
    root, original, rebuilt, recovery, prior, completed = _recovery(
        historical_install, tmp_path
    )
    report = json.loads(recovery.read_text())
    if alteration == "source":
        report["source"] = "0" * 40
    elif alteration == "recipe":
        report["commands"][2]["argv"].remove("--no-build-isolation")
    elif alteration == "claimed_equality":
        report["byte_identical"] = True
    elif alteration == "dependency_digest":
        report["dependencies"]["pip-3.2"] = "f" * 64
    elif alteration == "dependency_bytes":
        Path(report["dependency_artifacts"]["pip-3.2"]).write_bytes(b"changed")
    elif alteration == "dependency_identity":
        artifact = Path(report["dependency_artifacts"]["pip-3.2"])
        with zipfile.ZipFile(artifact, "w") as archive:
            archive.writestr("pip-3.2.dist-info/METADATA", "Name: pip\nVersion: 4.0\n")
        report["dependencies"]["pip-3.2"] = _sha(artifact)
    elif alteration == "smoke_command":
        report["commands"][-1]["argv"][1] = "2rev10"
    elif alteration == "smoke_bytes":
        Path(report["smoke_stdout"]).write_text("{}\n")
    elif alteration == "smoke_claim":
        report["smoke"]["value"] = "18"
    elif alteration == "prior":
        completed.chmod(0o600)
        completed.write_text(json.dumps({"target": "forged"}))
    elif alteration == "reusable":
        run = original.parents[3]
        (run / "still-reusable.json").write_text(json.dumps({"reusable": True}))
    else:
        (root / "results" / "other.json").write_text(json.dumps(_sha(original)))
    recovery.write_text(json.dumps(report))
    with pytest.raises(ValueError):
        functional.snapshot(root, original, recovery, rebuilt, prior, completed)
    assert original.is_file()


def test_functional_wheel_refuses_live_run(
    historical_install: tuple[Path, Path, Path],
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    root, original, rebuilt, recovery, prior, completed = _recovery(
        historical_install, tmp_path
    )
    relative = original.relative_to(root / "results")

    def active(
        _scope: Path, *, held_directory: tuple[int, Path] | None = None
    ) -> tuple[str, ...]:
        return (str(relative),)

    monkeypatch.setattr(retirement, "paths_in_use", active)
    with pytest.raises(ValueError, match="live process"):
        functional.snapshot(root, original, recovery, rebuilt, prior, completed)
    assert original.is_file()


def test_functional_wheel_accepts_recorded_scalar_smoke(
    historical_install: tuple[Path, Path, Path], tmp_path: Path
) -> None:
    root, original, rebuilt, recovery, prior, completed = _recovery(
        historical_install, tmp_path
    )
    report = json.loads(recovery.read_text())
    smoke = Path(report["smoke_stdout"])
    smoke.write_text("17\n")
    report["smoke"] = 17
    report["commands"][-1]["stdout_sha256"] = _sha(smoke)
    report["commands"][-1]["argv"] = [
        "venv/bin/number-compiler",
        "fermat",
        "--nth",
        "3",
    ]
    recovery.write_text(json.dumps(report))
    review = functional.snapshot(root, original, recovery, rebuilt, prior, completed)
    assert review["valid_acceptance"] is False


@pytest.mark.parametrize(
    "bad_record", ("missing", "duplicate", "digest", "size", "self", "extra")
)
def test_functional_wheel_rejects_invalid_record(
    tmp_path: Path, bad_record: str
) -> None:
    wheel = tmp_path / "bad-record.whl"
    _write_wheel(wheel, bad_record=bad_record)
    with pytest.raises(ValueError, match="RECORD"):
        functional.wheel_members(wheel)


def test_replay_cleanup_archive_rejects_reference_and_alias(tmp_path: Path) -> None:
    from devtools.maintenance import replay_wheel_retirement as replay

    archive = tmp_path / "archive"
    archive.mkdir()
    repository = tmp_path / "repository"
    repository.mkdir()
    wheel = archive / "replay.whl"
    wheel.write_bytes(b"generated")
    assert replay.archive_references(repository, archive, wheel, {})["groups"] == {}
    with pytest.raises(ValueError, match="outside scanned evidence"):
        replay.archive_references(repository, tmp_path, wheel, {}, roots=(repository,))
    reference = archive / "consumer.txt"
    reference.write_text(str(wheel))
    with pytest.raises(ValueError, match="references recovery wheel"):
        replay.archive_references(repository, archive, wheel, {})
    reference.write_text("../unrelated/" + wheel.name)
    replay.archive_references(repository, archive, wheel, {})
    reference.write_text("./" + wheel.name)
    with pytest.raises(ValueError, match="references recovery wheel"):
        replay.archive_references(repository, archive, wheel, {})
    reference.write_text(_sha(wheel))
    records: list[dict[str, object]] = []
    summary = replay.archive_references(
        repository, archive, wheel, {}, emit=records.append
    )
    assert str(reference) in str(records)
    assert "digest_reference" in str(summary["groups"])
    reference.unlink()
    alias = archive / "alias"
    alias.symlink_to(wheel)
    with pytest.raises(ValueError, match="alias references"):
        replay.archive_references(repository, archive, wheel, {})
    alias.unlink()
    alias.symlink_to(archive / "missing")
    records = []
    inventory = replay.archive_references(
        repository, archive, wheel, {}, emit=records.append
    )
    assert "unavailable" in str(inventory["groups"])
    assert str(alias) in str(records)


def test_replay_cleanup_revalidates_and_retires_only_generated_wheel(
    historical_install: tuple[Path, Path, Path],
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from devtools.maintenance import replay_wheel_retirement as replay

    root, original, rebuilt, recovery, review = _review_wheel(
        historical_install, tmp_path
    )
    finished = tmp_path / "wheel-completion.json"
    functional.apply(root, review, finished)
    outside = tmp_path.parent / (tmp_path.name + "-records")
    outside.mkdir()
    receipt = outside / "replay-review.json"
    old_review, old_completion = review.read_bytes(), finished.read_bytes()
    review.chmod(0o600)
    finished.chmod(0o600)
    altered_review = json.loads(old_review)
    altered_review["target"] = altered_review["target"].replace(
        "package-pure", "package-other"
    )
    review.write_text(json.dumps(altered_review))
    altered_completion = json.loads(old_completion)
    altered_completion["target"] = altered_review["target"]
    altered_completion["review_sha256"] = _sha(review)
    finished.write_text(json.dumps(altered_completion))
    with pytest.raises(ValueError, match="historical target path"):
        replay.replay_plan(root, tmp_path, review, finished, receipt)
    review.write_bytes(old_review)
    finished.write_bytes(old_completion)
    other_name = tmp_path / "another-py3-none-any.whl"
    other_name.write_bytes(rebuilt.read_bytes())
    altered_review = json.loads(old_review)
    altered_review["rebuilt"] = str(other_name)
    review.write_text(json.dumps(altered_review))
    altered_completion = json.loads(old_completion)
    altered_completion["review_sha256"] = _sha(review)
    finished.write_text(json.dumps(altered_completion))
    with pytest.raises(ValueError, match="basename differs"):
        replay.replay_plan(root, tmp_path, review, finished, receipt)
    other_name.unlink()
    review.write_bytes(old_review)
    finished.write_bytes(old_completion)
    hardlink = tmp_path / "hardlink.whl"
    os.link(rebuilt, hardlink)
    with pytest.raises(ValueError, match="single-link"):
        replay.replay_plan(root, tmp_path, review, finished, receipt)
    hardlink.unlink()
    stale_alias = tmp_path / "unrelated-stale"
    stale_alias.symlink_to(tmp_path / "missing-unrelated")
    with pytest.raises(ValueError, match="outside scanned archive"):
        replay.replay_plan(root, tmp_path, review, finished, tmp_path / "inside.json")
    replay.replay_plan(root, tmp_path, review, finished, receipt)
    inventory_file = receipt.with_name(receipt.name + ".inventory.jsonl")
    inventory_bytes = inventory_file.read_bytes()
    streamed = [json.loads(line) for line in inventory_bytes.splitlines()]
    assert any(
        row.get("path") == str(stale_alias) and row.get("relation") == "unavailable"
        for row in streamed
    )
    index = json.loads(receipt.read_text())
    assert index["links"]["groups"]["unavailable"]["count"] == 1
    assert stat.S_IMODE(inventory_file.stat().st_mode) == 0o400
    inventory_file.chmod(0o600)
    inventory_file.write_bytes(inventory_bytes + b"tamper")
    with pytest.raises(ValueError, match="stale"):
        replay.apply(root, receipt, outside / "inventory-refusal.json")
    inventory_file.write_bytes(inventory_bytes)
    inventory_file.chmod(0o400)
    with pytest.raises(ValueError, match="outside scanned archive"):
        replay.apply(root, receipt, tmp_path / "inside-completion.json")
    original_inspection = retirement.inspect_paths_in_use

    def live_process(
        scope: Path, *, held_directory: tuple[int, Path] | None = None
    ) -> tuple[str, ...]:
        assert scope == tmp_path and held_directory is not None
        return (rebuilt.relative_to(tmp_path).as_posix(),)

    monkeypatch.setattr(retirement, "inspect_paths_in_use", live_process)
    with pytest.raises(ValueError, match="live process"):
        replay.apply(root, receipt, outside / "live-refusal.json")
    monkeypatch.setattr(retirement, "inspect_paths_in_use", original_inspection)
    consumer = tmp_path / "consumer.txt"
    consumer.write_text(str(rebuilt))
    with pytest.raises(ValueError, match="references recovery wheel"):
        replay.apply(root, receipt, outside / "reference-refusal.json")
    consumer.unlink()
    saved = rebuilt.read_bytes()
    rebuilt.write_bytes(saved + b"tamper")
    with pytest.raises(ValueError, match="changed"):
        replay.apply(root, receipt, outside / "refused.json")
    assert rebuilt.exists()
    rebuilt.write_bytes(saved)
    # A changed inode or timestamp is correctly rejected even with the same bytes.
    with pytest.raises(ValueError, match="stale"):
        replay.apply(root, receipt, outside / "stale.json")
    receipt.unlink()
    receipt.with_name(receipt.name + ".inventory.jsonl").unlink()
    replay.replay_plan(root, tmp_path, review, finished, receipt)
    with pytest.raises(ValueError, match="require reconciliation"):
        replay.apply(root, receipt, outside / "unacknowledged.json")
    result = replay.apply(
        root, receipt, outside / "replay-completion.json", acknowledge_external=True
    )
    assert result["fresh_validation_required"] is True
    assert (
        not original.exists()
        and not rebuilt.exists()
        and recovery.exists()
        and review.exists()
        and finished.exists()
    )
    checked = replay.verify_completion(
        root, receipt, outside / "replay-completion.json"
    )
    assert checked["valid_acceptance"] is False
    assert checked["fresh_validation_required"] is True
    from devtools.maintenance import compact_replay_retirement as compact

    compact_index = outside / "compact.json"
    replay_options = argparse.Namespace(
        verify_replay=receipt,
        completion=outside / "replay-completion.json",
        receipt=compact_index,
        prior_review=None,
        prior_completion=None,
        prior_index=None,
        recovery=None,
        rebuilt=None,
        acknowledge_external_references=False,
    )
    summary = compact.verify_dispatch(root, replay_options, argparse.ArgumentParser())
    assert summary["valid_acceptance"] is False
    assert summary["fresh_validation_required"] is True
    assert summary["member_digest"] == checked["member_digest"]
    verified_inventory = inventory_file.read_bytes()
    inventory_file.chmod(0o600)
    inventory_file.write_bytes(verified_inventory + b"tamper")
    with pytest.raises(ValueError, match="bulky replay evidence changed"):
        compact.verify(root, compact_index)
    inventory_file.write_bytes(verified_inventory)
    inventory_file.chmod(0o400)
    original_compact = compact_index.read_bytes()
    forged = json.loads(original_compact)
    forged["historical_dependency_groups"] = {}
    compact_index.chmod(0o600)
    compact_index.write_text(json.dumps(forged))
    with pytest.raises(ValueError, match="historical projection differs"):
        compact.verify(root, compact_index)
    compact_index.write_bytes(original_compact)
    compact_index.chmod(0o400)
    # A missing bulky record without its own completed retirement is refused.
    original_inventory = inventory_file.read_bytes()
    inventory_file.unlink()
    with pytest.raises((ValueError, FileNotFoundError)):
        compact.verify(root, compact_index)
    inventory_file.write_bytes(original_inventory)

    original_archive_references = replay.archive_references

    def checked_inventory(
        repository: Path,
        archive: Path,
        target: Path,
        evidence: dict[Path, str],
        *,
        roots: tuple[Path, ...],
        emit: Callable[[dict[str, object]], None] | None = None,
    ) -> dict[str, object]:
        assert repository == root and target in (inventory_file, review)
        assert roots == tuple(sorted((tmp_path, outside)))
        assert archive == tmp_path.parent and evidence
        return original_archive_references(
            repository, archive, target, evidence, roots=roots, emit=emit
        )

    monkeypatch.setattr(replay, "archive_references", checked_inventory)
    unexpected = compact_index.with_name(compact_index.name + ".inventory.review.json")
    unexpected.write_text("unexpected")
    with pytest.raises(ValueError, match="unexpected compact retirement record"):
        compact.plan_cleanup(root, compact_index, inventory_file)
    unexpected.unlink()
    for field, target in (("inventory", inventory_file), ("historical_review", review)):

        def compact_live_process(
            scope: Path,
            *,
            held_directory: tuple[int, Path] | None = None,
            target_file: Path = target,
        ) -> tuple[str, ...]:
            return (target_file.relative_to(scope).as_posix(),)

        with monkeypatch.context() as patcher:
            patcher.setattr(retirement, "inspect_paths_in_use", compact_live_process)
            with pytest.raises(ValueError, match="live process"):
                compact.plan_cleanup(root, compact_index, target)
        reviewed = compact_index.with_name(
            compact_index.name + "." + field + ".review.json"
        )
        plan_options = argparse.Namespace(
            plan=target,
            recovery=tmp_path,
            prior_review=compact_index,
            prior_completion=None,
            prior_index=None,
            rebuilt=None,
            receipt=reviewed,
        )
        replay.plan_dispatch(root, plan_options, argparse.ArgumentParser())
        completed_record = compact_index.with_name(
            compact_index.name + "." + field + ".completion.json"
        )
        # The reviewed record itself stays byte- and identity-bound.
        target_stat = target.stat()
        target_bytes = target.read_bytes()
        target.chmod(stat.S_IMODE(target_stat.st_mode) | 0o200)
        target.write_bytes(target_bytes + b"tamper")
        with pytest.raises(ValueError, match="changed|differs"):
            compact.apply_cleanup(
                root, reviewed, completed_record, acknowledge_external=True
            )
        target.write_bytes(target_bytes)
        os.utime(target, ns=(target_stat.st_atime_ns, target_stat.st_mtime_ns))
        target.chmod(stat.S_IMODE(target_stat.st_mode))
        # Unrelated proof logs change the full store digest but not the target.
        unrelated = tmp_path / "later-proof.log"
        unrelated.write_text("new proof output for " + field)
        alias = tmp_path / "later-target-alias"
        alias.symlink_to(target)
        with pytest.raises(ValueError, match="alias references"):
            compact.apply_cleanup(
                root, reviewed, completed_record, acknowledge_external=True
            )
        alias.unlink()
        consumer = tmp_path / "later-target-consumer"
        consumer.write_text(str(target))
        with pytest.raises(ValueError, match="references recovery wheel"):
            compact.apply_cleanup(
                root, reviewed, completed_record, acknowledge_external=True
            )
        consumer.write_text(_sha(target))
        with pytest.raises(ValueError, match="stale"):
            compact.apply_cleanup(
                root, reviewed, completed_record, acknowledge_external=True
            )
        consumer.unlink()
        with pytest.raises(ValueError, match="reconciliation acknowledgement"):
            compact.apply_cleanup(root, reviewed, completed_record)
        compact.apply_cleanup(
            root, reviewed, completed_record, acknowledge_external=True
        )
        assert not target.exists()
        assert compact.verify(root, compact_index) == checked
    replay_options.verify_replay = compact_index
    replay_options.receipt = None
    assert (
        compact.verify_dispatch(root, replay_options, argparse.ArgumentParser())
        == checked
    )
    manifest_path = (
        root
        / "results"
        / str(json.loads(finished.read_text())["target"]).split("/package-pure/")[0]
        / "manifest.json"
    )
    manifest_bytes = manifest_path.read_bytes()
    manifest_path.write_bytes(manifest_bytes + b" ")
    with pytest.raises(ValueError, match="evidence changed"):
        compact.verify(root, compact_index)
    manifest_path.write_bytes(manifest_bytes)
    recovery.write_text("{}")
    with pytest.raises(ValueError, match="evidence changed"):
        compact.verify(root, compact_index)
    # The original verifier also refuses missing evidence.

    with pytest.raises((ValueError, FileNotFoundError)):
        replay.verify_completion(root, receipt, outside / "replay-completion.json")
