"""Verify the retained origin of a disposable installed pip package tree.

This helper issues no retirement and never treats historical evidence as a
current package acceptance. The original review and completion remain intact.
"""

from __future__ import annotations

import base64
import csv
import re
import subprocess
from pathlib import Path

from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list_instance,
    string_keyed_mapping,
)


def verify_pip_inputs(
    repository: Path,
    target: Path,
    review_path: Path,
    completion_path: Path,
    index_path: Path,
    source: dict[str, object],
    verification: dict[str, object],
    interpreter: Path,
    config: Path,
    manifest: Path,
    package_receipt: Path,
) -> tuple[Path, dict[str, object]]:
    """Bind one pip copy to prior completion, interpreter and installed RECORD."""
    from devtools.maintenance.installed_payload_retirement import (
        read_receipt,
        regular_file_sha256,
    )

    for path in (review_path, completion_path, index_path):
        if path.is_symlink() or not path.is_absolute() or path.resolve() != path:
            raise ValueError("prior retirement records must be absolute regular files")
        if path == repository or path.is_relative_to(repository):
            raise ValueError("prior retirement records must be outside the repository")
        if not path.is_file() or path.stat().st_mode & 0o222:
            raise ValueError("prior retirement record is missing or writable")
    review = read_receipt(review_path)
    completion = read_receipt(completion_path)
    index = read_receipt(index_path)
    old_target = target.parent / "number_compiler"
    relative_old = old_target.relative_to(repository / "results").as_posix()
    review_sha = regular_file_sha256(review_path)
    completion_sha = regular_file_sha256(completion_path)
    if (
        review.get("schema") != 1
        or review.get("kind") != "historical-installed-package-retirement"
        or review.get("valid_acceptance") is not False
        or review.get("repository") != str(repository)
        or review.get("target") != relative_old
        or review.get("source") != source
        or completion.get("schema") != 1
        or completion.get("kind") != "historical-retirement-complete"
        or completion.get("valid_acceptance") is not False
        or completion.get("target") != relative_old
        or completion.get("review_sha256") != review_sha
        or old_target.exists()
        or old_target.is_symlink()
    ):
        raise ValueError(
            "prior historical package retirement does not bind this environment"
        )
    retirements = index.get("retirements")
    if (
        index.get("valid_acceptance") is not False
        or review_path.parent != index_path.parent
        or completion_path.parent != index_path.parent
        or not is_object_list_instance(retirements)
    ):
        raise ValueError("prior retirement index is invalid")
    matching = [
        row
        for item in retirements
        if (row := string_keyed_mapping(item)) is not None
        and row.get("receipt") == review_path.name
        and row.get("target") == relative_old
    ]
    if (
        len(matching) != 1
        or matching[0].get("review") != review_sha
        or matching[0].get("completion") != completion_sha
        or matching[0].get("wheel") != review.get("wheel_sha256")
        or matching[0].get("commit") != source.get("git_commit")
        or matching[0].get("receipt_replay") is not True
    ):
        raise ValueError(
            "prior retirement index does not authenticate this receipt pair"
        )
    if (
        review.get("verification_sha256")
        != regular_file_sha256(target.parents[5] / "verification.json")
        or review.get("manifest_sha256") != regular_file_sha256(manifest)
        or review.get("package_receipt_sha256") != regular_file_sha256(package_receipt)
        or review.get("environment_config_sha256") != regular_file_sha256(config)
        or review.get("interpreter_target") != str(interpreter)
        or review.get("interpreter_sha256") != regular_file_sha256(interpreter)
        or review.get("wheel_sha256") != verification.get("wheel_sha256")
        or review.get("installed_python") != verification.get("installed_python")
    ):
        raise ValueError("prior package, environment or toolchain binding changed")
    commit = source.get("git_commit")
    pin = review.get("source_pin")
    if type(commit) is not str or pin != "refs/retention/source/" + commit:
        raise ValueError("prior source pin differs")
    pinned = subprocess.check_output(
        ["git", "rev-parse", "--verify", str(pin) + "^{commit}"],
        cwd=repository,
        text=True,
        timeout=30,
    ).strip()
    if pinned != commit:
        raise ValueError("prior source pin is missing or changed")
    dependencies = review.get("dependencies")
    if not is_object_list_instance(dependencies):
        raise ValueError("prior dependency inventory is missing")
    for item in dependencies:
        row = string_keyed_mapping(item)
        if row is None:
            raise ValueError("prior dependency is malformed")
        if (
            row.get("relation") == "unscanned_external_directory"
            and completion.get("external_reconciliation_acknowledged") is not True
        ):
            raise ValueError("prior external references were not reconciled")
    site = target.parent
    dist_infos = tuple(site.glob("pip-*.dist-info"))
    if len(dist_infos) != 1 or dist_infos[0].is_symlink() or not dist_infos[0].is_dir():
        raise ValueError("installed pip distribution identity is ambiguous")
    version = dist_infos[0].name.removeprefix("pip-").removesuffix(".dist-info")
    if not re.fullmatch(r"[0-9]+(?:\.[0-9]+)*", version):
        raise ValueError("installed pip version is not supported")
    python_version = target.parents[1].name
    if not re.fullmatch(r"python[0-9]+\.[0-9]+", python_version):
        raise ValueError("installed interpreter version is invalid")
    bundled = (
        interpreter.parent.parent
        / "lib"
        / python_version
        / "ensurepip"
        / "_bundled"
        / ("pip-" + version + "-py3-none-any.whl")
    )
    if bundled.resolve(strict=True) != bundled:
        raise ValueError("bundled pip wheel is linked")
    bundled_sha = regular_file_sha256(bundled)
    record = dist_infos[0] / "RECORD"
    record_sha = regular_file_sha256(record)
    if record.stat().st_size > 4 * 1024 * 1024:
        raise ValueError("installed pip RECORD is oversized")
    entries: dict[str, tuple[str, str]] = {}
    with record.open(newline="", encoding="utf-8") as stream:
        for record_row in csv.reader(stream):
            if len(record_row) != 3 or record_row[0] in entries:
                raise ValueError("installed pip RECORD is malformed")
            entries[record_row[0]] = record_row[1], record_row[2]
    files = {
        path.relative_to(site).as_posix(): path
        for path in target.rglob("*")
        if path.is_file() and not path.is_symlink()
    }
    listed = {name for name in entries if name.startswith("pip/")}
    if set(files) != listed:
        raise ValueError("installed pip RECORD does not cover the exact package")
    for name, path in files.items():
        digest, size = entries[name]
        if path.suffix == ".pyc":
            if digest or size:
                raise ValueError("generated pip bytecode RECORD is malformed")
        else:
            raw = bytes.fromhex(regular_file_sha256(path))
            expected = "sha256=" + base64.urlsafe_b64encode(raw).decode().rstrip("=")
            if digest != expected or size != str(path.stat().st_size):
                raise ValueError("installed pip RECORD does not match the file")
    return bundled, {
        "prior_review": str(review_path),
        "prior_review_sha256": review_sha,
        "prior_completion": str(completion_path),
        "prior_completion_sha256": completion_sha,
        "prior_index": str(index_path),
        "prior_index_sha256": regular_file_sha256(index_path),
        "pip_record": str(record),
        "pip_record_sha256": record_sha,
        "ensurepip_wheel": str(bundled),
        "ensurepip_wheel_sha256": bundled_sha,
    }
