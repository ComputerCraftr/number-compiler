"""Review a completed historical replay wheel for bounded retirement."""

from __future__ import annotations

import argparse
import fcntl
import hashlib
import json
import os
import re
import stat
import subprocess
import tomllib
from collections.abc import Callable
from dataclasses import asdict
from pathlib import Path

from devtools.maintenance.artifact_retention import (
    external_destination,
    file_record,
    reserve_completion,
    write_completion,
)
from devtools.maintenance.functional_wheel_retirement import (
    checked_recovery_recipe,
    external_recovery_file,
    historical_run_pattern,
    pinned_build_versions,
    refuse_reusable_receipts,
    wheel_members,
)
from number_compiler.arithmetic.contracts.input_validation import (
    string_keyed_mapping,
)


def archive_references(
    repository: Path,
    archive: Path,
    target: Path,
    evidence: dict[Path, str],
    *,
    emit: Callable[[dict[str, object]], None] | None = None,
    roots: tuple[Path, ...] | None = None,
) -> dict[str, object]:
    """Inventory links and reject unreviewed references without following links."""
    from devtools.maintenance import installed_payload_retirement as owner

    archive = archive.resolve(strict=True)
    target = external_recovery_file(repository, target)
    if not target.is_relative_to(archive):
        raise ValueError("recovery wheel is outside archive")
    absolute_needle = os.fsencode(target)
    target_digest = owner.regular_file_sha256(target).encode("ascii")
    inventory = hashlib.sha256()
    groups: dict[str, dict[str, object]] = {}

    def record(item: dict[str, object]) -> None:
        relation = str(item["relation"])
        group = groups.setdefault(
            relation, {"count": 0, "digest": hashlib.sha256(b"").hexdigest()}
        )
        count, digest = group["count"], group["digest"]
        if type(count) is not int or type(digest) is not str:
            raise ValueError("invalid inventory accumulator")
        encoded = (
            json.dumps(item, sort_keys=True, separators=(",", ":")).encode() + b"\n"
        )
        group["count"] = count + 1
        group["digest"] = hashlib.sha256(bytes.fromhex(digest) + encoded).hexdigest()
        if emit is not None and relation != "internal_file":
            emit(item)

    expected = {path.resolve(strict=True): digest for path, digest in evidence.items()}

    def fail(error: OSError) -> None:
        raise error

    selected = (archive,) if roots is None else roots
    if not any(target.is_relative_to(folder) for folder in selected):
        raise ValueError("target outside scanned evidence roots")
    for folder in selected:
        if (
            folder.resolve(strict=True) != folder
            or not folder.is_dir()
            or not folder.is_relative_to(archive)
        ):
            raise ValueError("invalid evidence root")
    walks = (os.walk(folder, followlinks=False, onerror=fail) for folder in selected)
    for root, dirs, files in (entry for walk in walks for entry in walk):
        dirs.sort()
        for name in sorted(dirs + files):
            path = Path(root) / name
            info = path.lstat()
            if stat.S_ISLNK(info.st_mode):
                text = os.readlink(path)
                lexical = Path(os.path.abspath(path.parent / text))
                resolved = path.resolve(strict=False)
                if any(
                    candidate == target or target.is_relative_to(candidate)
                    for candidate in (lexical, resolved)
                ):
                    raise ValueError(f"archive alias references recovery wheel: {path}")
                relation = (
                    "unavailable"
                    if not path.exists()
                    else "unscanned_directory"
                    if path.is_dir()
                    else "unscanned_external"
                    if not any(resolved.is_relative_to(folder) for folder in selected)
                    else "internal_file"
                )
                record(
                    {
                        "path": str(path),
                        "text": text,
                        "relation": relation,
                        "record": asdict(file_record(archive, path)),
                    }
                )
                continue
            if stat.S_ISDIR(info.st_mode):
                continue
            if not stat.S_ISREG(info.st_mode):
                raise ValueError(f"unsupported archive entry: {path}")
            if path == target:
                continue
            if os.path.samestat(info, target.stat()):
                raise ValueError(f"archive hard link references recovery wheel: {path}")
            if path in expected:
                if owner.regular_file_sha256(path) != expected[path]:
                    raise ValueError(f"recovery evidence changed: {path}")
                continue
            # Bind the complete scanned inventory, including binary files.
            content = hashlib.sha256()
            fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
            try:
                if not os.path.samestat(info, os.fstat(fd)):
                    raise ValueError(f"archive file changed: {path}")
                previous = b""
                relative_needle = os.fsencode(os.path.relpath(target, path.parent))
                relative_pattern = re.compile(
                    rb"(?<![A-Za-z0-9_./-])(?:\./)?"
                    + re.escape(relative_needle)
                    + rb"(?![A-Za-z0-9_./-])"
                )
                overlap = (
                    max(len(absolute_needle), len(relative_needle), len(target_digest))
                    + 4
                )
                digest_seen = False
                with os.fdopen(fd, "rb", closefd=False) as stream:
                    while block := stream.read(1024 * 1024):
                        content.update(block)
                        chunk = previous + block
                        if absolute_needle in chunk or (
                            relative_needle in chunk and relative_pattern.search(chunk)
                        ):
                            raise ValueError(
                                f"archive file references recovery wheel: {path}"
                            )
                        digest_seen = digest_seen or target_digest in chunk
                        previous = chunk[-overlap:]
                if (
                    os.fstat(fd).st_mtime_ns != info.st_mtime_ns
                    or os.fstat(fd).st_size != info.st_size
                ):
                    raise ValueError(f"archive file changed: {path}")
            finally:
                os.close(fd)
            if digest_seen:
                record(
                    {
                        "relation": "digest_reference",
                        "path": str(path),
                        "sha256": content.hexdigest(),
                    }
                )
            row = [
                str(path.relative_to(archive)),
                info.st_ino,
                info.st_size,
                info.st_mtime_ns,
                content.hexdigest(),
            ]
            inventory.update(json.dumps(row, separators=(",", ":")).encode() + b"\n")
    return {
        "groups": groups,
        "inventory_sha256": inventory.hexdigest(),
    }


def replay_snapshot(
    repository: Path,
    archive: Path,
    review: Path,
    completion: Path,
    *,
    lease_fd: int | None = None,
    emit: Callable[[dict[str, object]], None] | None = None,
) -> dict[str, object]:
    """Recheck a completed failed-wheel replay before retiring its scratch wheel."""
    from devtools.maintenance import installed_payload_retirement as owner

    repository = repository.resolve(strict=True)
    archive = archive.resolve(strict=True)
    review = external_recovery_file(repository, review)
    completion = external_recovery_file(repository, completion)
    prior = owner.read_receipt(review)
    done = owner.read_receipt(completion)
    source = string_keyed_mapping(prior.get("source"))
    if (
        prior.get("kind") != "historical-functional-wheel-retirement"
        or prior.get("valid_acceptance") is not False
        or done.get("kind") != "historical-functional-wheel-retirement-complete"
        or done.get("valid_acceptance") is not False
        or done.get("review_sha256") != owner.regular_file_sha256(review)
        or done.get("target") != prior.get("target")
        or source is None
        or type(source.get("git_commit")) is not str
        or type(source.get("git_tree")) is not str
        or type(prior.get("rebuilt")) is not str
        or type(prior.get("recovery")) is not str
        or type(prior.get("target")) is not str
    ):
        raise ValueError("completed functional replay is invalid")
    target_rel = Path(str(prior["target"]))
    if (
        target_rel.is_absolute()
        or ".." in target_rel.parts
        or len(target_rel.parts) != 6
        or target_rel.parts[0] != "runs"
        or target_rel.parts[2:5] != ("package-pure", "checks", "package_release")
        or not target_rel.name.endswith("-py3-none-any.whl")
        or not historical_run_pattern.fullmatch(target_rel.parts[1])
    ):
        raise ValueError("historical target path is invalid")
    original_record = string_keyed_mapping(prior.get("original_record"))
    if (
        original_record is None
        or original_record.get("path") != target_rel.as_posix()
        or original_record.get("digest") != prior.get("original_sha256")
    ):
        raise ValueError("historical wheel record differs")
    original = repository / "results" / target_rel
    if original.exists() or original.is_symlink():
        raise ValueError("original wheel retirement is incomplete")
    wheel = external_recovery_file(repository, Path(str(prior["rebuilt"])))
    recovery = external_recovery_file(repository, Path(str(prior["recovery"])))
    if wheel.name != original.name:
        raise ValueError("rebuilt wheel basename differs")
    if (
        not wheel.is_relative_to(archive)
        or not recovery.is_relative_to(archive)
        or not review.is_relative_to(archive)
        or not completion.is_relative_to(archive)
    ):
        raise ValueError("replay evidence is outside archive")
    if owner.regular_file_sha256(wheel) != prior.get(
        "rebuilt_sha256"
    ) or owner.regular_file_sha256(recovery) != prior.get("recovery_sha256"):
        raise ValueError("replay artifacts changed")
    digest, count = wheel_members(wheel)
    if digest != prior.get("member_digest") or count != prior.get("member_count"):
        raise ValueError("replay member contents changed")
    commit = str(source["git_commit"])
    pin = str(prior.get("source_pin"))
    if (
        pin != "refs/retention/source/" + commit
        or subprocess.check_output(
            ["git", "rev-parse", "--verify", pin + "^{commit}"],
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
    ):
        raise ValueError("replay source pin changed")
    run = repository / "results" / "runs" / target_rel.parts[1]
    refuse_reusable_receipts(run)
    manifest = owner.read_receipt(run / "manifest.json")
    if (
        owner.regular_file_sha256(run / "manifest.json") != prior.get("manifest_sha256")
        or manifest.get("outcome") != "failed"
        or manifest.get("reusable") is not False
    ):
        raise ValueError("historical failed run changed")
    project = tomllib.loads(
        subprocess.check_output(
            ["git", "show", commit + ":pyproject.toml"], cwd=repository, text=True
        )
    )
    required = pinned_build_versions(
        string_keyed_mapping(project.get("build-system")), manifest.get("tool_versions")
    )
    for name, expected in (("verification.json", prior.get("verification_sha256")),):
        if owner.regular_file_sha256(original.parent / name) != expected:
            raise ValueError("historical verification changed")
    if owner.regular_file_sha256(run / "package-pure.json") != prior.get(
        "package_receipt_sha256"
    ):
        raise ValueError("historical package receipt changed")
    for field in ("prior_review", "prior_completion"):
        evidence_name = prior.get(field)
        if type(evidence_name) is not str or owner.regular_file_sha256(
            external_recovery_file(repository, Path(evidence_name))
        ) != prior.get(field + "_sha256"):
            raise ValueError("historical prior evidence changed")
    locks = subprocess.check_output(
        ["git", "ls-tree", "-r", commit, "--", "pyproject.toml", "uv.lock"],
        cwd=repository,
        text=True,
    )
    if (
        locks != prior.get("source_locks")
        or manifest.get("git_source_before") != source
        or manifest.get("git_source_after") != source
    ):
        raise ValueError("historical source or locks changed")
    report = owner.read_receipt(recovery)
    if (
        report.get("tree") != source["git_tree"]
        or report.get("original_sha256") != prior.get("original_sha256")
        or report.get("historical_manifest") != prior.get("manifest_sha256")
    ):
        raise ValueError("recovery provenance changed")
    recipe = checked_recovery_recipe(repository, report, required, original.name)
    if (
        recipe != prior.get("recipe_inputs")
        or report.get("source") != commit
        or report.get("rebuilt_sha256") != prior.get("rebuilt_sha256")
    ):
        raise ValueError("replay recipe changed")
    held = None if lease_fd is None else (lease_fd, wheel.parent)
    active = owner.inspect_paths_in_use(archive, held_directory=held)
    rel = wheel.relative_to(archive).as_posix()
    if any(not path or path == rel or rel.startswith(path + "/") for path in active):
        raise ValueError("a live process references the recovery wheel")
    evidence = {
        review: owner.regular_file_sha256(review),
        completion: owner.regular_file_sha256(completion),
        recovery: owner.regular_file_sha256(recovery),
    }
    references = archive_references(repository, archive, wheel, evidence, emit=emit)
    return {
        "schema": 1,
        "kind": "historical-replay-wheel-retirement",
        "valid_acceptance": False,
        "fresh_validation_required": True,
        "archive": str(archive),
        "review": str(review),
        "completion": str(completion),
        "review_sha256": evidence[review],
        "completion_sha256": evidence[completion],
        "target": str(wheel),
        "target_record": asdict(file_record(archive, wheel)),
        "member_digest": digest,
        "member_count": count,
        "source": dict(source),
        "recipe_inputs": recipe,
        "recovery": str(recovery),
        "recovery_sha256": evidence[recovery],
        "links": references,
    }


def replay_plan(
    repository: Path, archive: Path, review: Path, completion: Path, receipt: Path
) -> dict[str, object]:
    from devtools.maintenance import installed_payload_retirement as owner

    archive = archive.resolve(strict=True)
    receipt = external_destination(repository, receipt)
    if receipt.is_relative_to(archive):
        raise ValueError("new replay review must be outside scanned archive")
    output = external_destination(
        repository, receipt.with_name(receipt.name + ".inventory.jsonl")
    )
    fd = os.open(output, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o400)
    try:
        with os.fdopen(fd, "wb") as stream:

            def emit(item: dict[str, object]) -> None:
                stream.write(
                    json.dumps(item, sort_keys=True, separators=(",", ":")).encode()
                    + b"\n"
                )

            result = replay_snapshot(repository, archive, review, completion, emit=emit)
            stream.flush()
            os.fsync(stream.fileno())
        directory_fd = os.open(output.parent, os.O_RDONLY | os.O_DIRECTORY)
        try:
            os.fsync(directory_fd)
        finally:
            os.close(directory_fd)
        result["inventory_path"] = str(output)
        result["inventory_file_sha256"] = owner.regular_file_sha256(output)
        owner.write_review(repository, receipt, result)
    except BaseException:
        output.unlink(missing_ok=True)
        raise
    return result


def apply(
    repository: Path,
    receipt: Path,
    completion: Path,
    *,
    acknowledge_external: bool = False,
) -> dict[str, object]:
    if type(acknowledge_external) is not bool:
        raise TypeError("external reconciliation acknowledgement must be bool")
    from devtools.maintenance import installed_payload_retirement as owner

    repository = repository.resolve(strict=True)
    receipt = external_recovery_file(repository, receipt)
    review_sha = owner.regular_file_sha256(receipt)
    reviewed = owner.read_receipt(receipt)
    if (
        reviewed.get("kind") != "historical-replay-wheel-retirement"
        or reviewed.get("valid_acceptance") is not False
    ):
        raise ValueError("invalid replay wheel review")
    paths = [reviewed.get(k) for k in ("archive", "review", "completion", "target")]
    if not all(type(value) is str for value in paths):
        raise ValueError("replay review paths are invalid")
    archive, review, previous, target = (Path(str(value)) for value in paths)
    if receipt.is_relative_to(archive) or completion.absolute().resolve(
        strict=False
    ).is_relative_to(archive):
        raise ValueError("new replay records must be outside scanned archive")
    fd = os.open(target.parent, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        inventory_name = reviewed.get("inventory_path")
        if type(inventory_name) is not str:
            raise ValueError("streamed inventory path is missing")
        inventory_file = external_recovery_file(repository, Path(inventory_name))
        if inventory_file.is_relative_to(archive):
            raise ValueError("streamed inventory must be outside scanned archive")
        inventory_sha = owner.regular_file_sha256(inventory_file)
        observed = replay_snapshot(repository, archive, review, previous, lease_fd=fd)
        observed["inventory_path"] = str(inventory_file)
        observed["inventory_file_sha256"] = inventory_sha
        if observed != reviewed:
            raise ValueError("replay wheel review is stale")
        inventory = string_keyed_mapping(reviewed.get("links"))
        if inventory is None:
            raise ValueError("archive inventory is invalid")
        groups = string_keyed_mapping(inventory.get("groups"))
        if groups is None:
            raise ValueError("archive inventory groups are invalid")
        needs_acknowledgement = False
        for name, value in groups.items():
            group = string_keyed_mapping(value)
            if group is None:
                raise ValueError("archive inventory group is invalid")
            count, digest = group.get("count"), group.get("digest")
            if type(count) is not int or count < 1 or type(digest) is not str:
                raise ValueError("archive inventory group is invalid")
            if name != "internal_file":
                needs_acknowledgement = True
        if needs_acknowledgement and not acknowledge_external:
            raise ValueError(
                "archive links and digest references require reconciliation acknowledgement"
            )
        destination = external_destination(repository, completion)
        if asdict(file_record(archive, target)) != reviewed["target_record"]:
            raise ValueError("recovery wheel changed")
        active = owner.inspect_paths_in_use(archive, held_directory=(fd, target.parent))
        rel = target.relative_to(archive).as_posix()
        if any(
            not path or path == rel or rel.startswith(path + "/") for path in active
        ):
            raise ValueError("a live process references the recovery wheel")
        if (
            owner.regular_file_sha256(receipt) != review_sha
            or owner.regular_file_sha256(inventory_file) != inventory_sha
        ):
            raise ValueError("replay review or streamed inventory changed")
        record = string_keyed_mapping(reviewed.get("target_record"))
        if record is None or owner.regular_file_sha256(target) != record.get("digest"):
            raise ValueError("recovery wheel changed")
        descriptor = reserve_completion(destination)
        try:
            target.unlink()
            result: dict[str, object] = {
                "schema": 1,
                "kind": "historical-replay-wheel-retirement-complete",
                "valid_acceptance": False,
                "fresh_validation_required": True,
                "review_sha256": owner.regular_file_sha256(receipt),
                "target": str(target),
                "external_reconciliation_acknowledged": acknowledge_external,
            }
            write_completion(descriptor, result)
        finally:
            os.close(descriptor)
        return result
    finally:
        os.close(fd)


def plan_dispatch(
    repository: Path, options: argparse.Namespace, parser: argparse.ArgumentParser
) -> dict[str, object]:
    """Dispatch the existing recovery options to the appropriate review."""
    from devtools.maintenance import (
        functional_wheel_retirement,
        installed_payload_retirement,
    )

    if (
        options.prior_review is not None
        and installed_payload_retirement.read_receipt(options.prior_review).get("kind")
        == "historical-compact-replay"
    ):
        from devtools.maintenance import compact_replay_retirement

        compact = installed_payload_retirement.read_receipt(options.prior_review)
        if (
            options.recovery is None
            or not options.recovery.is_dir()
            or options.recovery.resolve() != Path(str(compact.get("archive")))
            or options.rebuilt is not None
            or options.prior_completion is not None
            or options.prior_index is not None
        ):
            parser.error(
                "compact record review requires only its archive and compact index"
            )
        field = (
            "inventory"
            if str(options.plan.absolute()) == compact.get("inventory_path")
            else "historical_review"
        )
        if compact.get(field + "_retirement_review") != str(options.receipt.absolute()):
            parser.error("compact record review destination differs")
        return compact_replay_retirement.plan_cleanup(
            repository, options.prior_review, options.plan
        )
    if (
        options.recovery is not None
        and options.recovery.is_dir()
        and options.rebuilt is None
    ):
        if (
            options.prior_review is None
            or options.prior_completion is None
            or options.prior_index is not None
        ):
            parser.error("replay review requires prior review and completion")
        if installed_payload_retirement.read_receipt(options.prior_review).get(
            "rebuilt"
        ) != str(options.plan.absolute()):
            parser.error("plan target differs from reviewed rebuilt wheel")
        return replay_plan(
            repository,
            options.recovery,
            options.prior_review,
            options.prior_completion,
            options.receipt,
        )
    if (
        options.recovery is None
        or options.rebuilt is None
        or options.prior_review is None
        or options.prior_completion is None
        or options.prior_index is not None
    ):
        parser.error(
            "functional wheel review needs recovery, rebuilt and prior records"
        )
    return functional_wheel_retirement.plan(
        repository,
        options.plan,
        options.receipt,
        recovery=options.recovery,
        rebuilt=options.rebuilt,
        prior_review=options.prior_review,
        prior_completion=options.prior_completion,
    )


def verify_completion(
    repository: Path, receipt: Path, completion: Path
) -> dict[str, object]:
    """Verify compact historical evidence without either wheel or live acceptance."""
    from devtools.maintenance import installed_payload_retirement as owner

    repository = repository.resolve(strict=True)
    receipt = external_recovery_file(repository, receipt)
    completion = external_recovery_file(repository, completion)
    index = owner.read_receipt(receipt)
    done = owner.read_receipt(completion)
    if (
        index.get("kind") != "historical-replay-wheel-retirement"
        or index.get("valid_acceptance") is not False
        or index.get("fresh_validation_required") is not True
        or done.get("kind") != "historical-replay-wheel-retirement-complete"
        or done.get("valid_acceptance") is not False
        or done.get("fresh_validation_required") is not True
        or done.get("target") != index.get("target")
        or done.get("review_sha256") != owner.regular_file_sha256(receipt)
    ):
        raise ValueError("invalid compact replay completion")
    inventory_name = index.get("inventory_path")
    if type(inventory_name) is not str or owner.regular_file_sha256(
        external_recovery_file(repository, Path(inventory_name))
    ) != index.get("inventory_file_sha256"):
        raise ValueError("retained streamed inventory changed")
    for field in ("review", "completion", "recovery"):
        name = index.get(field)
        if type(name) is not str or owner.regular_file_sha256(
            external_recovery_file(repository, Path(name))
        ) != index.get(field + "_sha256"):
            raise ValueError("retained replay evidence changed")
    source = string_keyed_mapping(index.get("source"))
    recipe = string_keyed_mapping(index.get("recipe_inputs"))
    if (
        source is None
        or type(source.get("git_commit")) is not str
        or type(source.get("git_tree")) is not str
        or recipe is None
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
    ):
        raise ValueError("compact replay source pin changed")
    smoke = recipe.get("smoke_stdout")
    if type(smoke) is not str or owner.regular_file_sha256(
        external_recovery_file(repository, Path(smoke))
    ) != recipe.get("smoke_sha256"):
        raise ValueError("retained smoke changed")
    return {
        "valid_acceptance": False,
        "fresh_validation_required": True,
        "member_digest": index["member_digest"],
        "member_count": index["member_count"],
        "source": dict(source),
    }
