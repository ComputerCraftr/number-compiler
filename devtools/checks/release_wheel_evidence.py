"""Validate guarded wheel-pair provenance for release receipts."""

from __future__ import annotations

import json
from collections.abc import Callable, Mapping
from pathlib import Path

from devtools.checks.test_run_evidence import file_sha256
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list,
    string_keyed_mapping,
)


def validate_package_guard(
    run: Path,
    kind: str,
    step: Mapping[str, object],
    source: Mapping[str, object],
    promotion: Mapping[str, object] | None = None,
) -> None:
    """Require the actual retained installation build before accepting its wheel."""
    from devtools.checks.validation_policy import (
        POLICY_VERSION,
        PYTHON_MEMORY_BYTES,
        PYTHON_TEST_SECONDS,
    )

    flag = {"native": "--all-native-extensions", "pure": "--pure-python"}[kind]
    command = step.get("command")
    name = f"package-{kind}"
    destination = str(run / name)
    if promotion is not None:
        scratch = promotion.get("scratch_destination")
        if (
            not isinstance(scratch, str)
            or not Path(scratch).is_absolute()
            or promotion.get("outcome") != "verified"
            or promotion.get("source") != source
            or promotion.get("command") != command
        ):
            raise ValueError(f"{kind} package promotion has invalid provenance")
        destination = scratch
    if (
        step.get("name") != name
        or not is_object_list(command)
        or not command
        or not isinstance(command[0], str)
        or not Path(command[0]).is_absolute()
        or command[1:]
        != [
            "-m",
            "devtools.checks.package_release",
            flag,
            "--retain-installation",
            "--output-dir",
            destination,
        ]
        or step.get("policy_version") != POLICY_VERSION
        or step.get("timeout_seconds") != PYTHON_TEST_SECONDS
        or step.get("memory_bytes") != PYTHON_MEMORY_BYTES
        or step.get("evidence_mode") != "acceptance"
        or step.get("outcome") != "completed"
        or step.get("process_outcome") != "completed"
        or type(step.get("child_returncode")) is not int
        or step.get("child_returncode") != 0
        or step.get("cleanup_confirmed") is not True
        or step.get("git_state_stable_for_mode") is not True
        or step.get("git_revision_stable") is not True
        or source.get("git_dirty") is not False
        or step.get("git_source_before") != source
        or step.get("git_source_after") != source
    ):
        raise ValueError(f"{kind} package lacks a matching successful build guard")


def validate_wheel_pair(
    run: Path,
    steps: tuple[Mapping[str, object], ...],
    source: Mapping[str, object],
    *,
    durable: bool = False,
    one_step: Callable[[tuple[Mapping[str, object], ...], str], Mapping[str, object]],
    safe_relative_file: Callable[[Path, object], Path],
    validate_guard: Callable[
        [
            Path,
            str,
            Mapping[str, object],
            Mapping[str, object],
            Mapping[str, object] | None,
        ],
        None,
    ],
) -> tuple[dict[str, object], list[Path]]:
    from devtools.checks.installed_distribution import wheel_file_identity
    from number_compiler.kernels._native_build import EXTENSION_FLAGS

    row = one_step(steps, "installed-wheel-pair")
    if row.get("outcome") != "completed" or row.get("git_source") != source:
        raise ValueError(
            "Python receipt lacks a completed same-source installed wheel pair"
        )
    if durable and row.get("durable_promotion") is not True:
        raise ValueError("durable wheel pair lacks promoted package evidence")
    wheels: dict[str, object] = {}
    paths: list[Path] = []
    for kind in ("native", "pure"):
        promotions = [
            item for item in steps if item.get("name") == f"package-{kind}-promotion"
        ]
        if len(promotions) > 1:
            raise ValueError("duplicate package promotion")
        promotion = promotions[0] if promotions else None
        if (durable or row.get("durable_promotion") is True) and promotion is None:
            raise ValueError("durable package has no promotion receipt")
        validate_guard(run, kind, one_step(steps, f"package-{kind}"), source, promotion)
        record = string_keyed_mapping(row.get(f"{kind}_wheel"))
        if record is None:
            raise ValueError("installed wheel pair is malformed")
        path = safe_relative_file(run, record.get("path"))
        if path.parent != run / f"package-{kind}" / "checks" / "package_release":
            raise ValueError("tested wheel is outside its guarded build output")
        digest = record.get("sha256")
        raw_extensions = record.get("extensions")
        identity = record.get("file_identity")
        if (
            type(digest) is not str
            or file_sha256(path) != digest
            or not is_object_list(raw_extensions)
            or any(type(item) is not str for item in raw_extensions)
            or not is_object_list(identity)
            or len(identity) != 3
            or any(type(item) is not int for item in identity)
            or list(wheel_file_identity(path)) != identity
        ):
            raise ValueError(f"{kind} tested wheel identity does not match its receipt")
        extensions = list(raw_extensions)
        if kind == "native" and set(extensions) != set(EXTENSION_FLAGS):
            raise ValueError(
                "native tested wheel does not contain the full extension set"
            )
        if kind == "pure" and extensions:
            raise ValueError("pure tested wheel unexpectedly declares extensions")
        verification_path = path.parent / "verification.json"
        verification = string_keyed_mapping(json.loads(verification_path.read_bytes()))
        if (
            verification is None
            or verification.get("wheel") != path.name
            or verification.get("wheel_sha256") != digest
            or verification.get("wheel_file_identity")
            != (
                promotion.get("source_wheel_identity")
                if promotion is not None
                else identity
            )
        ):
            raise ValueError(
                f"{kind} wheel differs from its package verification report"
            )
        if promotion is not None:
            from devtools.checks.artifact_promotion import verify_promoted_artifact

            inventory = promotion.get("artifacts")
            if not is_object_list(inventory):
                raise ValueError("package promotion has no artifact inventory")
            for selected in (path, verification_path):
                relative = selected.relative_to(run).as_posix()
                actual = file_sha256(selected)
                matching = [
                    item
                    for raw in inventory
                    if (item := string_keyed_mapping(raw)) is not None
                    and item.get("path") == relative
                    and item.get("sha256") == actual
                ]
                if len(matching) != 1:
                    raise ValueError(
                        "package artifact differs from promotion inventory"
                    )
                verify_promoted_artifact(run, relative, actual)
        wheels[kind] = {
            "path": path.relative_to(run).as_posix(),
            "sha256": digest,
            "extensions": extensions,
            "file_identity": identity,
        }
        paths.extend((path, path.parent / "verification.json"))
    return wheels, paths
