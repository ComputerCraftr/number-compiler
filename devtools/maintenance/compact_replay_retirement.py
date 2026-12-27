"""Compact completed failed-wheel replay evidence without granting acceptance."""

from __future__ import annotations

import argparse
import fcntl
import hashlib
import json
import os
import subprocess
import sys
from dataclasses import asdict
from pathlib import Path

from devtools.maintenance import installed_payload_retirement as owner
from devtools.maintenance import replay_wheel_retirement as replay
from devtools.maintenance.artifact_retention import (
    external_destination,
    file_record,
    reserve_completion,
    write_completion,
)
from devtools.maintenance.functional_wheel_retirement import external_recovery_file
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list_instance,
    string_keyed_mapping,
)


def _receipt_file(repository: Path, name: object) -> Path:
    if type(name) is not str:
        raise ValueError("compact replay evidence path is invalid")
    return external_recovery_file(repository, Path(name))


def _actionable_groups(path: Path) -> dict[str, dict[str, object]]:
    """Recompute the canonical per-relation chain from the streamed records."""
    groups: dict[str, dict[str, object]] = {}
    with path.open("rb") as stream:
        while line := stream.readline(1024 * 1024 + 1):
            if len(line) > 1024 * 1024:
                raise ValueError("streamed replay inventory record is too large")
            row = string_keyed_mapping(json.loads(line))
            if row is None or type(row.get("relation")) is not str:
                raise ValueError("streamed replay inventory record is invalid")
            relation = str(row["relation"])
            if relation not in (
                "unavailable",
                "unscanned_directory",
                "unscanned_external",
                "digest_reference",
            ):
                raise ValueError("unexpected streamed replay relation")
            group = groups.setdefault(
                relation, {"count": 0, "digest": hashlib.sha256(b"").hexdigest()}
            )
            count, digest = group["count"], group["digest"]
            if type(count) is not int or type(digest) is not str:
                raise ValueError("invalid compact inventory count")
            canonical = (
                json.dumps(row, sort_keys=True, separators=(",", ":")).encode() + b"\n"
            )
            if canonical != line:
                raise ValueError("streamed replay inventory is noncanonical")
            group["count"] = count + 1
            group["digest"] = hashlib.sha256(
                bytes.fromhex(digest) + canonical
            ).hexdigest()
    return groups


def _historical_counts(review: dict[str, object]) -> dict[str, dict[str, object]]:
    dependencies = review.get("dependencies")
    if not is_object_list_instance(dependencies):
        raise ValueError("historical dependency inventory is missing")
    groups: dict[str, dict[str, object]] = {}
    for item in dependencies:
        row = string_keyed_mapping(item)
        if row is None or type(row.get("relation")) is not str:
            raise ValueError("historical dependency inventory is invalid")
        name = str(row["relation"])
        group = groups.setdefault(
            name, {"count": 0, "digest": hashlib.sha256(b"").hexdigest()}
        )
        count, digest = group["count"], group["digest"]
        if type(count) is not int or type(digest) is not str:
            raise ValueError("historical dependency count is invalid")
        encoded = (
            json.dumps(row, sort_keys=True, separators=(",", ":")).encode() + b"\n"
        )
        group["count"] = count + 1
        group["digest"] = hashlib.sha256(bytes.fromhex(digest) + encoded).hexdigest()
    return groups


def compact_snapshot(
    repository: Path, review: Path, completion: Path
) -> dict[str, object]:
    """Check the complete replay once, preserving compact, source-bound evidence."""
    repository = repository.resolve(strict=True)
    review = _receipt_file(repository, str(review))
    completion = _receipt_file(repository, str(completion))
    checked = replay.verify_completion(repository, review, completion)
    index = owner.read_receipt(review)
    old_review = _receipt_file(repository, index.get("review"))
    old_completion = _receipt_file(repository, index.get("completion"))
    inventory = _receipt_file(repository, index.get("inventory_path"))
    historical = owner.read_receipt(old_review)
    historical_done = owner.read_receipt(old_completion)
    if (
        historical.get("kind") != "historical-functional-wheel-retirement"
        or historical.get("valid_acceptance") is not False
        or historical_done.get("kind")
        != "historical-functional-wheel-retirement-complete"
        or historical_done.get("valid_acceptance") is not False
        or historical_done.get("review_sha256") != index.get("review_sha256")
        or historical_done.get("target") != historical.get("target")
        or historical.get("member_digest") != checked.get("member_digest")
        or historical.get("member_count") != checked.get("member_count")
        or historical.get("source") != checked.get("source")
    ):
        raise ValueError("historical functional replay does not match")
    groups = string_keyed_mapping(string_keyed_mapping(index.get("links")) or {})
    if groups is None:
        raise ValueError("replay inventory summary is missing")
    expected = string_keyed_mapping(groups.get("groups"))
    if expected is None:
        raise ValueError("replay inventory groups are missing")
    actual = _actionable_groups(inventory)
    if actual != {k: v for k, v in expected.items() if k != "internal_file"}:
        raise ValueError("streamed replay inventory differs from its summary")
    target_name = historical.get("target")
    if type(target_name) is not str:
        raise ValueError("historical wheel target is missing")
    relative = Path(target_name)
    if (
        relative.is_absolute()
        or ".." in relative.parts
        or len(relative.parts) != 6
        or relative.parts[0] != "runs"
    ):
        raise ValueError("historical wheel target is invalid")
    original = repository / "results" / relative
    rebuilt_name = index.get("target")
    if type(rebuilt_name) is not str:
        raise ValueError("rebuilt wheel target is invalid")
    rebuilt = Path(rebuilt_name)
    if (
        original.exists()
        or original.is_symlink()
        or rebuilt.exists()
        or rebuilt.is_symlink()
    ):
        raise ValueError("wheel reappeared after completed retirement")
    run = repository / "results" / "runs" / relative.parts[1]
    for path, key in (
        (run / "manifest.json", "manifest_sha256"),
        (original.parent / "verification.json", "verification_sha256"),
        (run / "package-pure.json", "package_receipt_sha256"),
    ):
        if owner.regular_file_sha256(path) != historical.get(key):
            raise ValueError("historical receipt changed")
    source = string_keyed_mapping(checked.get("source"))
    if source is None or type(source.get("git_commit")) is not str:
        raise ValueError("historical source is missing")
    commit = str(source["git_commit"])
    actual_locks = subprocess.check_output(
        ["git", "ls-tree", "-r", commit, "--", "pyproject.toml", "uv.lock"],
        cwd=repository,
        text=True,
    )
    if actual_locks != historical.get("source_locks"):
        raise ValueError("historical source locks changed")
    recipe = string_keyed_mapping(index.get("recipe_inputs"))
    target_record = string_keyed_mapping(index.get("target_record"))
    if (
        recipe is None
        or target_record is None
        or type(target_record.get("digest")) is not str
    ):
        raise ValueError("replay recipe or target record is missing")
    return {
        "schema": 1,
        "kind": "historical-compact-replay",
        "valid_acceptance": False,
        "fresh_validation_required": True,
        "repository": str(repository),
        "archive": index["archive"],
        "replay_review": str(review),
        "replay_review_sha256": owner.regular_file_sha256(review),
        "replay_completion": str(completion),
        "replay_completion_sha256": owner.regular_file_sha256(completion),
        "historical_review": str(old_review),
        "historical_review_sha256": owner.regular_file_sha256(old_review),
        "historical_completion": str(old_completion),
        "historical_completion_sha256": owner.regular_file_sha256(old_completion),
        "inventory_path": str(inventory),
        "inventory_file_sha256": owner.regular_file_sha256(inventory),
        "recovery": index["recovery"],
        "recovery_sha256": index["recovery_sha256"],
        "source": checked["source"],
        "source_locks": historical["source_locks"],
        "member_digest": checked["member_digest"],
        "member_count": checked["member_count"],
        "original_target": str(original),
        "rebuilt_target": str(rebuilt),
        "original_sha256": historical["original_sha256"],
        "rebuilt_sha256": target_record["digest"],
        "manifest": str(run / "manifest.json"),
        "manifest_sha256": historical["manifest_sha256"],
        "verification": str(original.parent / "verification.json"),
        "verification_sha256": historical["verification_sha256"],
        "package_receipt": str(run / "package-pure.json"),
        "package_receipt_sha256": historical["package_receipt_sha256"],
        "smoke": recipe["smoke_stdout"],
        "smoke_sha256": recipe["smoke_sha256"],
        "recipe_inputs": dict(recipe),
        "archive_inventory": dict(groups),
        "historical_dependency_groups": _historical_counts(historical),
    }


def plan(
    repository: Path, review: Path, completion: Path, receipt: Path
) -> dict[str, object]:
    """Write an immutable compact index; no payload is removed."""
    receipt = external_destination(repository, receipt)
    compact = compact_snapshot(repository, review, completion)
    for field in ("inventory", "historical_review"):
        for kind in ("review", "completion"):
            destination = receipt.with_name(
                receipt.name + "." + field + "." + kind + ".json"
            )
            compact[field + "_retirement_" + kind] = str(
                external_destination(repository, destination)
            )
    owner.write_review(repository, receipt, compact)
    return compact


def _verify_removal(
    repository: Path,
    compact_receipt: Path,
    compact: dict[str, object],
    field: str,
    target: Path,
) -> None:
    name = "inventory" if field == "inventory_path" else field
    review_path = _receipt_file(repository, compact.get(name + "_retirement_review"))
    completion_path = _receipt_file(
        repository, compact.get(name + "_retirement_completion")
    )
    review = owner.read_receipt(review_path)
    completion = owner.read_receipt(completion_path)
    if (
        review.get("kind") != "historical-compact-record-retirement"
        or review.get("valid_acceptance") is not False
        or review.get("compact_sha256") != owner.regular_file_sha256(compact_receipt)
        or review.get("target") != str(target)
        or completion.get("kind") != "historical-compact-record-retirement-complete"
        or completion.get("valid_acceptance") is not False
        or completion.get("fresh_validation_required") is not True
        or completion.get("target") != str(target)
        or completion.get("review_sha256") != owner.regular_file_sha256(review_path)
    ):
        raise ValueError("compact record retirement completion is invalid")


def verify(repository: Path, receipt: Path) -> dict[str, object]:
    """Verify retained compact evidence without the two retired bulky records."""
    repository = repository.resolve(strict=True)
    receipt = _receipt_file(repository, str(receipt))
    value = owner.read_receipt(receipt)
    if (
        value.get("kind") != "historical-compact-replay"
        or value.get("valid_acceptance") is not False
        or value.get("fresh_validation_required") is not True
        or value.get("repository") != str(repository)
    ):
        raise ValueError("invalid compact replay index")
    for field in (
        "replay_review",
        "replay_completion",
        "historical_completion",
        "recovery",
        "manifest",
        "verification",
        "package_receipt",
        "smoke",
    ):
        name = value.get(field)
        if field in ("manifest", "verification", "package_receipt"):
            if type(name) is not str:
                raise ValueError("retained historical receipt path is invalid")
            path = Path(name)
            if (
                not path.is_relative_to(repository / "results" / "runs")
                or path.resolve(strict=True) != path
            ):
                raise ValueError("retained historical receipt path is invalid")
        else:
            path = _receipt_file(repository, name)
        if owner.regular_file_sha256(path) != value.get(field + "_sha256"):
            raise ValueError("retained compact replay evidence changed")
    for field in ("historical_review", "inventory_path"):
        name = value.get(field)
        if type(name) is not str:
            raise ValueError("compact replay retired record path is missing")
        path = Path(name)
        digest_key = (
            "inventory_file_sha256" if field == "inventory_path" else field + "_sha256"
        )
        if path.exists() or path.is_symlink():
            if owner.regular_file_sha256(
                external_recovery_file(repository, path)
            ) != value.get(digest_key):
                raise ValueError("retained bulky replay evidence changed")
            if field == "historical_review":
                original_review = owner.read_receipt(path)
                if _historical_counts(original_review) != value.get(
                    "historical_dependency_groups"
                ) or original_review.get("original_sha256") != value.get(
                    "original_sha256"
                ):
                    raise ValueError("compact historical projection differs")
            else:
                inventory = string_keyed_mapping(value.get("archive_inventory"))
                expected = (
                    string_keyed_mapping(inventory.get("groups"))
                    if inventory is not None
                    else None
                )
                if expected is None or _actionable_groups(path) != {
                    key: row for key, row in expected.items() if key != "internal_file"
                }:
                    raise ValueError("compact streamed projection differs")
        else:
            _verify_removal(repository, receipt, value, field, path)
    for field in ("original_target", "rebuilt_target"):
        name = value.get(field)
        if type(name) is not str or not Path(name).is_absolute():
            raise ValueError("compact replay wheel target is invalid")
        path = Path(name)
        if path.exists() or path.is_symlink():
            raise ValueError("wheel reappeared after completed retirement")
    previous = owner.read_receipt(Path(str(value["replay_review"])))
    target_record = string_keyed_mapping(previous.get("target_record"))
    if target_record is None or target_record.get("digest") != value.get(
        "rebuilt_sha256"
    ):
        raise ValueError("compact rebuilt identity differs")
    done = owner.read_receipt(Path(str(value["replay_completion"])))
    historical_done = owner.read_receipt(Path(str(value["historical_completion"])))
    if (
        previous.get("kind") != "historical-replay-wheel-retirement"
        or previous.get("valid_acceptance") is not False
        or previous.get("fresh_validation_required") is not True
        or previous.get("review_sha256") != value.get("historical_review_sha256")
        or previous.get("inventory_file_sha256") != value.get("inventory_file_sha256")
        or previous.get("member_digest") != value.get("member_digest")
        or previous.get("member_count") != value.get("member_count")
        or previous.get("source") != value.get("source")
        or previous.get("archive") != value.get("archive")
        or previous.get("target") != value.get("rebuilt_target")
        or previous.get("completion_sha256")
        != value.get("historical_completion_sha256")
        or previous.get("recovery_sha256") != value.get("recovery_sha256")
        or previous.get("recipe_inputs") != value.get("recipe_inputs")
        or previous.get("links") != value.get("archive_inventory")
        or done.get("kind") != "historical-replay-wheel-retirement-complete"
        or done.get("valid_acceptance") is not False
        or done.get("fresh_validation_required") is not True
        or done.get("review_sha256") != value.get("replay_review_sha256")
        or done.get("target") != value.get("rebuilt_target")
        or historical_done.get("kind")
        != "historical-functional-wheel-retirement-complete"
        or historical_done.get("valid_acceptance") is not False
        or historical_done.get("review_sha256") != value.get("historical_review_sha256")
        or historical_done.get("target")
        != str(Path(str(value["original_target"])).relative_to(repository / "results"))
    ):
        raise ValueError("compact replay completion chain differs")
    source = string_keyed_mapping(value.get("source"))
    if (
        source is None
        or type(source.get("git_commit")) is not str
        or type(source.get("git_tree")) is not str
    ):
        raise ValueError("compact replay source is invalid")
    commit = str(source["git_commit"])
    if (
        subprocess.check_output(
            [
                "git",
                "rev-parse",
                "--verify",
                "refs/retention/source/" + commit + "^{commit}",
            ],
            cwd=repository,
            text=True,
        ).strip()
        != commit
        or subprocess.check_output(
            ["git", "rev-parse", "--verify", commit + "^{tree}"],
            cwd=repository,
            text=True,
        ).strip()
        != source["git_tree"]
        or subprocess.check_output(
            ["git", "ls-tree", "-r", commit, "--", "pyproject.toml", "uv.lock"],
            cwd=repository,
            text=True,
        )
        != value.get("source_locks")
    ):
        raise ValueError("compact replay source pin or locks changed")
    manifest = owner.read_receipt(Path(str(value["manifest"])))
    if (
        manifest.get("outcome") != "failed"
        or manifest.get("reusable") is not False
        or manifest.get("git_source_before") != source
        or manifest.get("git_source_after") != source
    ):
        raise ValueError("compact historical source or failure changed")
    return {
        "valid_acceptance": False,
        "fresh_validation_required": True,
        "member_digest": value["member_digest"],
        "member_count": value["member_count"],
        "source": dict(source),
    }


def cleanup_snapshot(
    repository: Path,
    compact_receipt: Path,
    target: Path,
    *,
    lease_fd: int | None = None,
    own_review: Path | None = None,
    emit: bool = False,
) -> dict[str, object]:
    """Recheck a compact record, its equivalence and candidate-scoped uses."""
    repository = repository.resolve(strict=True)
    compact_receipt = _receipt_file(repository, str(compact_receipt))
    verify(repository, compact_receipt)
    compact = owner.read_receipt(compact_receipt)
    target = _receipt_file(repository, str(target))
    allowed = {
        str(compact.get("inventory_path")): (
            "inventory",
            compact.get("inventory_file_sha256"),
        ),
        str(compact.get("historical_review")): (
            "historical_review",
            compact.get("historical_review_sha256"),
        ),
    }
    if str(target) not in allowed:
        raise ValueError("target is not a completed compact replay record")
    field, digest = allowed[str(target)]
    if owner.regular_file_sha256(target) != digest:
        raise ValueError("compact replay target changed")
    archive_name = compact.get("archive")
    if type(archive_name) is not str:
        raise ValueError("compact replay archive is missing")
    archive = Path(archive_name).resolve(strict=True)
    original_review = Path(str(compact["historical_review"]))
    inventory = Path(str(compact["inventory_path"]))
    if original_review.exists() and inventory.exists():
        fresh = compact_snapshot(
            repository,
            Path(str(compact["replay_review"])),
            Path(str(compact["replay_completion"])),
        )
        if any(compact.get(key) != value for key, value in fresh.items()):
            raise ValueError("compact replay equivalence changed")
    scope = Path(
        os.path.commonpath(
            (repository, archive, original_review.parent, inventory.parent)
        )
    )
    if scope == Path(scope.anchor):
        raise ValueError("compact replay reference scope is too broad")
    held = None if lease_fd is None else (lease_fd, target.parent)
    active = owner.inspect_paths_in_use(scope, held_directory=held)
    rel = target.relative_to(scope).as_posix()
    if any(not path or path == rel or rel.startswith(path + "/") for path in active):
        raise ValueError("a live process references the compact replay record")
    evidence: dict[Path, str] = {
        compact_receipt: owner.regular_file_sha256(compact_receipt)
    }
    for key in (
        "replay_review",
        "replay_completion",
        "historical_completion",
        "recovery",
        "smoke",
    ):
        path = _receipt_file(repository, compact.get(key))
        evidence[path] = owner.regular_file_sha256(path)
    for name in ("inventory", "historical_review"):
        for kind in ("review", "completion"):
            field_name = name + "_retirement_" + kind
            path_name = compact.get(field_name)
            if type(path_name) is not str:
                raise ValueError("compact retirement destination is missing")
            path = Path(path_name)
            if path.exists() or path.is_symlink():
                retired_name = compact.get(
                    "inventory_path" if name == "inventory" else "historical_review"
                )
                if type(retired_name) is not str:
                    raise ValueError("compact prior target is missing")
                retired = Path(retired_name)
                if path != own_review:
                    if retired.exists() or retired.is_symlink():
                        raise ValueError("unexpected compact retirement record")
                    _verify_removal(repository, compact_receipt, compact, name, retired)
                evidence[path] = owner.regular_file_sha256(
                    _receipt_file(repository, path_name)
                )
    if own_review is not None:
        evidence[own_review] = owner.regular_file_sha256(own_review)

    def emit_reference(item: dict[str, object]) -> None:
        print(json.dumps(item, sort_keys=True, separators=(",", ":")), file=sys.stderr)

    # The common parent provides relative names, not authority to read sibling projects.
    stores = {archive, repository / "results", inventory.parent, compact_receipt.parent}
    roots = tuple(
        sorted(path for path in stores if not stores.intersection(path.parents))
    )
    inventory_summary = replay.archive_references(
        repository,
        scope,
        target,
        evidence,
        roots=roots,
        emit=emit_reference if emit else None,
    )
    return {
        "schema": 1,
        "kind": "historical-compact-record-retirement",
        "valid_acceptance": False,
        "fresh_validation_required": True,
        "repository": str(repository),
        "scope": str(scope),
        "compact": str(compact_receipt),
        "compact_sha256": owner.regular_file_sha256(compact_receipt),
        "target": str(target),
        "target_record": asdict(file_record(scope, target)),
        "field": field,
        "references": inventory_summary,
    }


def plan_cleanup(
    repository: Path, compact_receipt: Path, target: Path
) -> dict[str, object]:
    """Create the predetermined immutable cleanup review; never remove files."""
    compact = owner.read_receipt(
        _receipt_file(repository.resolve(strict=True), str(compact_receipt))
    )
    field = (
        "inventory"
        if str(target) == compact.get("inventory_path")
        else "historical_review"
    )
    receipt = _path_destination(compact.get(field + "_retirement_review"))
    result = cleanup_snapshot(repository, compact_receipt, target, emit=True)
    owner.write_review(repository, receipt, result)
    return result


def _path_destination(value: object) -> Path:
    if type(value) is not str or not Path(value).is_absolute():
        raise ValueError("compact retirement destination is invalid")
    return Path(value)


def _cleanup_comparison(review: dict[str, object]) -> dict[str, object]:
    """Compare target-bound and actionable evidence after a fresh full scan.

    The full inventory digest remains in the immutable review as historical
    evidence. New unrelated ordinary files and internal links cannot change a
    dependency on this target; the live scan still rejects direct references,
    hard links and aliases before this comparison.
    """
    references = string_keyed_mapping(review.get("references"))
    if (
        references is None
        or set(references) != {"groups", "inventory_sha256"}
        or type(references.get("inventory_sha256")) is not str
    ):
        raise ValueError("compact reference inventory is invalid")
    groups = string_keyed_mapping(references.get("groups"))
    if groups is None:
        raise ValueError("compact reference groups are invalid")
    result = dict(review)
    result["references"] = {
        "groups": {
            name: value for name, value in groups.items() if name != "internal_file"
        }
    }
    return result


def apply_cleanup(
    repository: Path,
    receipt: Path,
    completion: Path,
    *,
    acknowledge_external: bool = False,
) -> dict[str, object]:
    """Recheck the compact review, live use and source before a scoped unlink."""
    if type(acknowledge_external) is not bool:
        raise TypeError("external reconciliation acknowledgement must be bool")
    repository = repository.resolve(strict=True)
    receipt = _receipt_file(repository, str(receipt))
    review_sha = owner.regular_file_sha256(receipt)
    reviewed = owner.read_receipt(receipt)
    if (
        reviewed.get("kind") != "historical-compact-record-retirement"
        or reviewed.get("valid_acceptance") is not False
    ):
        raise ValueError("invalid compact record retirement review")
    compact_receipt = _receipt_file(repository, reviewed.get("compact"))
    compact = owner.read_receipt(compact_receipt)
    field = reviewed.get("field")
    if field not in ("inventory", "historical_review"):
        raise ValueError("compact record retirement field is invalid")
    if receipt != _path_destination(
        compact.get(str(field) + "_retirement_review")
    ) or completion.absolute() != _path_destination(
        compact.get(str(field) + "_retirement_completion")
    ):
        raise ValueError("compact record retirement destination differs")
    target = _receipt_file(repository, reviewed.get("target"))
    fd = os.open(target.parent, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        observed = cleanup_snapshot(
            repository, compact_receipt, target, lease_fd=fd, own_review=receipt
        )
        if _cleanup_comparison(observed) != _cleanup_comparison(reviewed):
            raise ValueError("compact record retirement review is stale")
        references = string_keyed_mapping(reviewed.get("references"))
        groups = (
            string_keyed_mapping(references.get("groups"))
            if references is not None
            else None
        )
        if groups is None:
            raise ValueError("compact reference groups are invalid")
        needs_acknowledgement = False
        for name, value in groups.items():
            group = string_keyed_mapping(value)
            if (
                group is None
                or type(group.get("count")) is not int
                or type(group.get("digest")) is not str
            ):
                raise ValueError("compact reference group is invalid")
            if name != "internal_file":
                needs_acknowledgement = True
        if needs_acknowledgement and not acknowledge_external:
            raise ValueError(
                "compact references require reconciliation acknowledgement"
            )
        destination = external_destination(repository, completion)
        scope = Path(str(reviewed["scope"]))
        if asdict(file_record(scope, target)) != reviewed.get("target_record"):
            raise ValueError("compact replay target changed")
        active = owner.inspect_paths_in_use(scope, held_directory=(fd, target.parent))
        rel = target.relative_to(scope).as_posix()
        if any(
            not path or path == rel or rel.startswith(path + "/") for path in active
        ):
            raise ValueError("a live process references the compact replay record")
        if owner.regular_file_sha256(
            receipt
        ) != review_sha or owner.regular_file_sha256(compact_receipt) != reviewed.get(
            "compact_sha256"
        ):
            raise ValueError("compact record review changed")
        descriptor = reserve_completion(destination)
        try:
            target.unlink()
            result: dict[str, object] = {
                "schema": 1,
                "kind": "historical-compact-record-retirement-complete",
                "valid_acceptance": False,
                "fresh_validation_required": True,
                "target": str(target),
                "review_sha256": review_sha,
                "external_reconciliation_acknowledged": acknowledge_external,
            }
            write_completion(descriptor, result)
        finally:
            os.close(descriptor)
        return result
    finally:
        os.close(fd)


def verify_dispatch(
    repository: Path, options: argparse.Namespace, parser: argparse.ArgumentParser
) -> dict[str, object]:
    """Dispatch verification or compaction through the existing CLI owner."""
    if options.completion is None or any(
        (
            options.prior_review,
            options.prior_completion,
            options.prior_index,
            options.recovery,
            options.rebuilt,
            options.acknowledge_external_references,
        )
    ):
        parser.error("--verify-replay requires --completion and optional --receipt")
    if options.receipt is not None:
        return plan(
            repository, options.verify_replay, options.completion, options.receipt
        )
    index = owner.read_receipt(options.verify_replay)
    if index.get("kind") == "historical-compact-replay":
        if index.get("replay_completion") != str(options.completion.absolute()):
            parser.error("compact replay completion differs")
        return verify(repository, options.verify_replay)
    return replay.verify_completion(
        repository, options.verify_replay, options.completion
    )
