"""Issue and join locally owned, exact-source Python/proof release receipts."""

from __future__ import annotations

import json
import os
import stat
from collections.abc import Mapping
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path, PurePosixPath

from devtools.checks.test_run_evidence import (
    file_sha256,
    validate_parallel_release,
)
from devtools.git_source import PreserveAcceptanceCheckoutError, git_source
from devtools.runs import EvidenceRun
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list,
    string_keyed_mapping,
)

LANE_CONTRACT_STEP = "release-lane-contract"
_ORIGIN_SCHEMA = 1
_STORE_MODE = 0o700
_FILE_MODE = 0o600


@dataclass(frozen=True, slots=True)
class _Receipt:
    directory: Path
    lane: str
    manifest: Mapping[str, object]
    origin: Mapping[str, object]
    validation: Mapping[str, object]


def record_lane_contract(
    run: EvidenceRun, lane: str, *, details: Mapping[str, object]
) -> None:
    """Record the exact full-lane intent before acceptance work starts."""
    if lane not in {"python", "proofs"} or details.get("scope") != "full":
        raise ValueError("release receipts require a full Python or proof lane")
    run.record(
        {
            "name": LANE_CONTRACT_STEP,
            "outcome": "declared",
            "lane": lane,
            **dict(details),
        }
    )


def record_guard_interruption(
    run: EvidenceRun,
    name: str,
    source_before: Mapping[str, object],
    detail: str,
    *,
    acceptance: bool,
) -> None:
    """Record an escaped interrupt as unverified descendant cleanup."""
    try:
        run.record(
            {
                "name": name,
                "outcome": "measurement_failed",
                "process_outcome": "interrupted",
                "detail": f"guard cleanup unconfirmed after KeyboardInterrupt: {detail}",
                "cleanup_confirmed": False,
                "git_source_before": source_before,
                "git_source_after": None,
                "git_state_stable_for_mode": False if acceptance else None,
            }
        )
    except BaseException as error:
        if acceptance:
            raise PreserveAcceptanceCheckoutError(
                f"guard cleanup is unconfirmed and refusal evidence could not be "
                f"saved; preserving checkout at {run.root}"
            ) from error
        raise


def _identity(path: Path) -> list[int]:
    info = path.lstat()
    if not stat.S_ISREG(info.st_mode):
        raise ValueError(f"release artifact is not a regular file: {path.name}")
    return [info.st_dev, info.st_ino, info.st_ctime_ns]


def _ordinary_directory(path: Path, *, mode: int | None = None) -> os.stat_result:
    info = path.lstat()
    if not stat.S_ISDIR(info.st_mode):
        raise ValueError(f"release evidence directory is not ordinary: {path}")
    if info.st_uid != os.geteuid():
        raise ValueError(f"release evidence directory has a foreign owner: {path}")
    if mode is not None and stat.S_IMODE(info.st_mode) != mode:
        raise ValueError(f"release evidence directory has unsafe permissions: {path}")
    return info


def _run_store(repository: Path) -> Path:
    from devtools.checks.durable_receipts import (
        ensure_private_run_store,
    )

    runs = ensure_private_run_store(repository)
    _ordinary_directory(runs.parent, mode=0o700)
    _ordinary_directory(runs, mode=0o700)
    return runs


def _trusted_run_directory(directory: Path, repository: Path) -> Path:
    runs = _run_store(repository)
    if directory.is_symlink():
        raise ValueError("receipt run directory cannot be a symlink")
    from devtools.checks.durable_receipts import require_durable_receipt_root

    candidate = require_durable_receipt_root(directory, repository)
    if candidate.parent != runs or candidate == runs:
        raise ValueError("receipt must be a direct child inside the durable run store")
    if not candidate.exists():
        raise ValueError("receipt run directory does not exist")
    candidate = candidate.resolve(strict=True)
    _ordinary_directory(candidate)
    return candidate


def validate_lane_output_path(output: Path | None, repository: Path) -> None:
    """Require caller-selected acceptance output to be a fresh run-store child."""
    if output is None:
        return
    runs = _run_store(repository)
    if output.is_symlink():
        raise ValueError("acceptance output cannot be a symlink")
    from devtools.checks.durable_receipts import require_durable_receipt_root

    candidate = require_durable_receipt_root(output, repository)
    if candidate.parent != runs:
        raise ValueError("acceptance output must be a direct durable run-store child")
    if candidate.exists():
        raise ValueError("acceptance output must be fresh")


def _read_manifest(directory: Path) -> tuple[bytes, dict[str, object]]:
    path = directory / "manifest.json"
    if path.is_symlink() or not path.is_file():
        raise ValueError("receipt manifest is missing or unsafe")
    payload = path.read_bytes()
    decoded: object = json.loads(payload)
    manifest = string_keyed_mapping(decoded)
    if manifest is None:
        raise ValueError("receipt manifest is not an object")
    return payload, dict(manifest)


def _steps(manifest: Mapping[str, object]) -> tuple[Mapping[str, object], ...]:
    raw = manifest.get("steps")
    if not is_object_list(raw):
        raise ValueError("receipt has no ordered step records")
    rows: list[Mapping[str, object]] = []
    for item in raw:
        row = string_keyed_mapping(item)
        if row is None:
            raise ValueError("receipt contains a malformed step")
        rows.append(row)
    return tuple(rows)


def _one_step(
    steps: tuple[Mapping[str, object], ...], name: str
) -> Mapping[str, object]:
    matches = [step for step in steps if step.get("name") == name]
    if len(matches) != 1:
        raise ValueError(f"receipt must contain exactly one {name} record")
    return matches[0]


def _contract(manifest: Mapping[str, object], lane: str) -> Mapping[str, object]:
    matches = [
        row
        for row in _steps(manifest)
        if row.get("name") == LANE_CONTRACT_STEP and row.get("lane") == lane
    ]
    if len(matches) != 1:
        raise ValueError(f"receipt has no unique {lane} full-lane contract")
    contract = matches[0]
    if contract.get("scope") != "full" or contract.get("outcome") != "declared":
        raise ValueError("receipt is not a complete acceptance lane")
    return contract


def _clean_source(
    manifest: Mapping[str, object], repository: Path
) -> Mapping[str, object]:
    before = string_keyed_mapping(manifest.get("git_source_before"))
    after = string_keyed_mapping(manifest.get("git_source_after"))
    current = git_source(repository).as_dict()
    keys = ("git_commit", "git_tree", "git_object_format")
    if (
        before is None
        or after is None
        or before.get("git_dirty") is not False
        or after.get("git_dirty") is not False
        or current.get("git_dirty") is not False
        or any(before.get(key) != after.get(key) for key in keys)
        or any(before.get(key) != current.get(key) for key in keys)
        or manifest.get("git_identity_unchanged") is not True
        or manifest.get("acceptance_verified") is not True
        or manifest.get("outcome") != "completed"
        or manifest.get("evidence_mode") != "acceptance"
    ):
        raise ValueError(
            "receipt is stale or lacks a clean completed acceptance source"
        )
    return before


def _safe_relative_file(root: Path, relative: object) -> Path:
    if type(relative) is not str:
        raise ValueError("receipt artifact path must be a string")
    part = PurePosixPath(relative)
    if (
        part.is_absolute()
        or not part.parts
        or any(p in {"", ".", ".."} for p in part.parts)
    ):
        raise ValueError("receipt artifact path is not a safe relative path")
    candidate = root
    for component in part.parts:
        candidate = candidate / component
        if candidate.is_symlink():
            raise ValueError("receipt artifact path contains a symlink")
    if not candidate.is_file():
        raise ValueError("receipt artifact is missing")
    return candidate


safe_relative_file = _safe_relative_file


def artifact_record(run: Path, path: Path) -> dict[str, object]:
    """Bind a run-owned artifact to its file identity and contents."""
    if not path.is_relative_to(run):
        raise ValueError("release artifact escaped its run directory")
    relative = path.relative_to(run).as_posix()
    verified = _safe_relative_file(run, relative)
    return {
        "path": relative,
        "sha256": file_sha256(verified),
        "file_identity": _identity(verified),
    }


def _unique_artifacts(run: Path, paths: list[Path]) -> list[dict[str, object]]:
    seen: set[str] = set()
    artifacts: list[dict[str, object]] = []
    for path in paths:
        item = artifact_record(run, path)
        relative = item["path"]
        assert isinstance(relative, str)
        if relative not in seen:
            seen.add(relative)
            artifacts.append(item)
    return artifacts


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


def _wheel_pair(
    run: Path,
    steps: tuple[Mapping[str, object], ...],
    source: Mapping[str, object],
    *,
    durable: bool = False,
) -> tuple[dict[str, object], list[Path]]:
    from devtools.checks.installed_distribution import wheel_file_identity
    from number_compiler.kernels._native_build import EXTENSION_FLAGS

    row = _one_step(steps, "installed-wheel-pair")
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
        validate_package_guard(
            run, kind, _one_step(steps, f"package-{kind}"), source, promotion
        )
        record = string_keyed_mapping(row.get(f"{kind}_wheel"))
        if record is None:
            raise ValueError("installed wheel pair is malformed")
        path = _safe_relative_file(run, record.get("path"))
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


def validate_python_worker_plan(
    requested_workers: int,
    request: Mapping[str, object] | None,
    report: Mapping[str, object],
) -> None:
    """Require the complete release selection and an honest effective worker cap."""
    from devtools.checks.pytest_commands import RELEASE_MARK

    effective = report.get("workers")
    if (
        request is None
        or request.get("suite") != "all"
        or request.get("selectors") != ["tests"]
        or request.get("mark") != RELEASE_MARK
        or request.get("workers") != requested_workers
        or type(effective) is not int
        or not 1 <= effective <= requested_workers
    ):
        raise ValueError("Python pytest worker request or effective plan is invalid")


def _validate_python(
    directory: Path, repository: Path, manifest: Mapping[str, object]
) -> dict[str, object]:
    import json

    from devtools.checks.pytest_commands import RELEASE_MARK
    from devtools.checks.quality_workers import INDEPENDENT_QUALITY
    from devtools.checks.release_workers import MAX_WORKERS
    from devtools.checks.validation_policy import evidence_limits

    steps = _steps(manifest)
    source = _clean_source(manifest, repository)
    contract = _contract(manifest, "python")
    if contract.get("policy_inputs") != {"limits": evidence_limits()}:
        raise ValueError("Python receipt used different validation limits")
    configured_workers = contract.get("pytest_workers")
    quality_workers = contract.get("quality_workers")
    if (
        type(configured_workers) is not int
        or not 1 <= configured_workers <= MAX_WORKERS
        or quality_workers != configured_workers
        or contract.get("pytest_suite") != "all"
        or contract.get("pytest_selectors") != ["tests"]
        or contract.get("pytest_mark") != RELEASE_MARK
    ):
        raise ValueError("Python receipt used a narrowed or inconsistent worker plan")
    required = {
        "python-toolchain": "completed",
        "pyright-locked-install": "completed",
        "quality-independent": "completed",
        "quality-worker-outcomes": "validated",
        "mypy": "completed",
        "pyright-coverage": "complete",
        "policy": "completed",
        "package": "completed",
        "package-native": "completed",
        "package-pure": "completed",
        "native-source-stage": "completed",
        "installed-wheel-pair": "completed",
    }
    for name, outcome in required.items():
        if _one_step(steps, name).get("outcome") != outcome:
            raise ValueError(f"Python receipt did not pass {name}")
    worker_step = _one_step(steps, "quality-worker-outcomes")
    expected_quality = sorted(INDEPENDENT_QUALITY)
    request_path = directory / "quality-request.json"
    worker_request = string_keyed_mapping(json.loads(request_path.read_bytes()))
    worker_outcomes_path = directory / "quality-workers" / "outcomes.json"
    worker_outcomes = json.loads(worker_outcomes_path.read_bytes())
    worker_rows = (
        tuple(string_keyed_mapping(value) for value in worker_outcomes)
        if is_object_list(worker_outcomes)
        else ()
    )
    raw_commands = (
        worker_request.get("commands") if worker_request is not None else None
    )
    command_names = (
        tuple(
            command[0]
            for command in raw_commands
            if is_object_list(command) and len(command) == 2 and type(command[0]) is str
        )
        if is_object_list(raw_commands)
        else ()
    )
    outcome_names = tuple(row.get("name") for row in worker_rows if row is not None)
    if (
        worker_step.get("worker_count") != quality_workers
        or worker_step.get("checks") != expected_quality
        or worker_step.get("request_sha256") != file_sha256(request_path)
        or worker_step.get("outcomes_sha256") != file_sha256(worker_outcomes_path)
        or worker_request is None
        or worker_request.get("workers") != quality_workers
        or len(command_names) != len(expected_quality)
        or set(command_names) != set(expected_quality)
        or len(worker_rows) != len(expected_quality)
        or any(row is None for row in worker_rows)
        or any(type(name) is not str for name in outcome_names)
        or len(set(outcome_names)) != len(expected_quality)
        or set(outcome_names) != set(expected_quality)
        or any(
            type(row.get("returncode")) is not int or row.get("returncode") != 0
            for row in worker_rows
            if row is not None
        )
    ):
        raise ValueError("Python quality worker report is incomplete or mismatched")
    diagnostics = [
        row
        for row in steps
        if isinstance(row.get("name"), str)
        and str(row["name"]).startswith("pyright-")
        and str(row["name"]).endswith("-diagnostics")
    ]
    if not diagnostics or any(row.get("outcome") != "clean" for row in diagnostics):
        raise ValueError("Python receipt has incomplete Pyright batch coverage")
    bounded = contract.get("pytest_mode") == "bounded"
    bounded_artifacts: list[Path] = []
    junit = directory / "all.xml"
    request_path = directory / "all-request.json"
    if bounded:
        from devtools.checks.bounded_release_evidence import (
            validate_bounded_release,
            validate_source_unit,
            validate_unit_partition,
        )

        coverage_step = _one_step(steps, "bounded-shard-coverage")
        if coverage_step.get("outcome") != "verified":
            raise ValueError("bounded coverage was not verified")
        wheels, wheel_artifacts = _wheel_pair(
            directory, steps, source, durable=manifest.get("durable_receipts") is True
        )
        report, bounded_artifacts = validate_bounded_release(
            directory, coverage_step, source, wheels
        )
        if _one_step(steps, "unit-evidence").get("outcome") != "validated":
            raise ValueError("unit evidence was not verified")
        report, unit_paths = validate_unit_partition(
            directory, repository, _one_step(steps, "unit"), report, configured_workers
        )
        if _one_step(steps, "source-unit-evidence").get("outcome") != "validated":
            raise ValueError("source unit evidence was not verified")
        source_guard = _one_step(steps, "source-unit")
        if any(
            steps.index(source_guard) >= steps.index(_one_step(steps, name))
            for name in ("native-source-stage", "package-native", "package-pure")
        ):
            raise ValueError("source unit gate must precede native and wheel builds")
        source_nodes, source_paths = validate_source_unit(
            directory, repository, source_guard, configured_workers
        )
        from devtools.checks.pytest_plan import read_nodes

        installed_nodes = {
            name
            for name, _ in read_nodes(directory / "unit-workers/collection/nodes.json")
        }
        if source_nodes != installed_nodes:
            raise ValueError("source and installed unit selections differ")
        bounded_artifacts.extend(source_paths)
        bounded_artifacts.extend(unit_paths)
    else:
        for name in ("all", "all-evidence"):
            expected = "completed" if name == "all" else "validated"
            if _one_step(steps, name).get("outcome") != expected:
                raise ValueError(f"Python receipt did not pass {name}")
        junit = directory / "all.xml"
        report = validate_parallel_release(
            junit,
            repository,
            full=True,
            require_acceptance=True,
            require_acceptance_verified=True,
        )
        request_path = directory / "all-request.json"
        all_request = string_keyed_mapping(json.loads(request_path.read_text()))
        validate_python_worker_plan(configured_workers, all_request, report)
    pyright_path = directory / "pyright-diagnostics.json"
    pyright_report = string_keyed_mapping(json.loads(pyright_path.read_bytes()))
    coverage = _one_step(steps, "pyright-coverage")
    if (
        pyright_report is None
        or pyright_report.get("complete") is not True
        or pyright_report.get("coverage_complete") is not True
        or pyright_report.get("files_assigned_complete") is not True
        or pyright_report.get("diagnostics_complete") is not True
        or pyright_report.get("covered_source_count")
        != pyright_report.get("source_count")
        or coverage.get("diagnostics_sha256") != file_sha256(pyright_path)
    ):
        raise ValueError(
            "Python Pyright report does not establish complete source coverage"
        )
    artifact_paths = [
        directory / "quality-request.json",
        directory / "quality-workers" / "outcomes.json",
        pyright_path,
        directory / "package" / "checks" / "package_release" / "verification.json",
        directory
        / "package-native"
        / "checks"
        / "package_release"
        / "verification.json",
    ]
    if bounded:
        artifact_paths.extend(bounded_artifacts)
    else:
        workers = directory / "all-workers"
        shards = report.get("shards")
        if not is_object_list(shards):
            raise ValueError("Python worker report has no shard inventory")
        artifact_paths.extend(
            [
                junit,
                request_path,
                workers / "summary.json",
                workers / "outcomes.json",
                workers / "weights.json",
                workers / "schedule.json",
                workers / "parallel-outcome.json",
                workers / "serial-outcome.json",
                workers / "collection" / "nodes.json",
            ]
        )
        for shard in shards:
            data = string_keyed_mapping(shard)
            shard_name = data.get("name") if data is not None else None
            if (
                type(shard_name) is not str
                or "/" in shard_name
                or shard_name in {".", ".."}
            ):
                raise ValueError("Python worker report has an invalid shard name")
            child = workers / shard_name
            artifact_paths.extend(
                (
                    child / "all.xml",
                    child / "all.phases.jsonl",
                    child / "selection.json",
                )
            )
    for row in diagnostics:
        diagnostics_name = row.get("diagnostics_file")
        if type(diagnostics_name) is str:
            artifact_paths.append(directory / diagnostics_name)
    wheels, wheel_artifacts = _wheel_pair(
        directory, steps, source, durable=manifest.get("durable_receipts") is True
    )
    artifact_paths.extend(wheel_artifacts)
    artifacts = _unique_artifacts(directory, artifact_paths)
    return {
        "source": dict(source),
        "scope": "full",
        "tests": report.get("tests"),
        "serial_seconds": report.get("serial_seconds"),
        "wall_seconds": report.get("wall_seconds"),
        "wheels": wheels,
        "artifacts": artifacts,
    }


def _validate_proofs(
    directory: Path, repository: Path, manifest: Mapping[str, object]
) -> dict[str, object]:
    from devtools.checks.isabelle_registry import discover_sessions, release_proof_roots
    from devtools.checks.release_export_catalog import release_exports
    from devtools.checks.validation_policy import evidence_limits
    from devtools.paths import isabelle_root

    steps = _steps(manifest)
    source = _clean_source(manifest, repository)
    contract = _contract(manifest, "proofs")
    if contract.get("policy_inputs") != {"limits": evidence_limits()}:
        raise ValueError("proof receipt used different validation limits")
    if contract.get("session_selection") != "all registered release roots":
        raise ValueError("proof receipt is not the full registered release selection")
    version = _one_step(steps, "isabelle-version")
    version_observation = _one_step(steps, "isabelle-version-observation")
    proof = _one_step(steps, "proofs")
    build_summary = _one_step(steps, "proof-build-session-summary")
    if (
        version.get("outcome") != "completed"
        or version_observation.get("outcome") != "observed"
        or type(version_observation.get("tool_versions")) is not dict
        or proof.get("outcome") != "completed"
        or build_summary.get("outcome") != "observed"
        or build_summary.get("over_budget_finished_sessions") != []
    ):
        raise ValueError("proof receipt lacks a successful bounded full build")
    tool_versions = string_keyed_mapping(version_observation.get("tool_versions"))
    isabelle_version = (
        tool_versions.get("isabelle") if tool_versions is not None else None
    )
    if type(isabelle_version) is not str or not isabelle_version:
        raise ValueError("proof receipt has no Isabelle version identity")
    theory_root = isabelle_root(repository)
    declared = discover_sessions(theory_root)
    roots = release_proof_roots(declared, root=theory_root)
    inventory = proof.get("session_build_inventory")
    selected = proof.get("selected_root_sessions")
    if (
        not is_object_list(inventory)
        or any(type(item) is not str for item in inventory)
        or not is_object_list(selected)
        or tuple(selected) != roots
        or not set(roots) <= set(inventory)
        or proof.get("session_build_inventory_count") != len(inventory)
        or build_summary.get("inventory_sessions") != inventory
        or build_summary.get("inventory_count") != len(inventory)
        or build_summary.get("failed_sessions") != []
        or build_summary.get("unmatched_native_session_statuses") != []
        or build_summary.get("not_attempted_or_unclassified_sessions") != []
    ):
        raise ValueError(
            "proof receipt does not cover the registered release dependency closure"
        )
    specs = release_exports()
    expected_export_names = {item.name for item in specs}
    export_rows: list[dict[str, object]] = []
    artifact_paths: list[Path] = [
        directory / "proofs.log",
        directory / "isabelle-version.log",
    ]
    for item in specs:
        name = item.name
        export_name = item.export_name
        package_path = item.package_path
        package = repository / "src" / "number_compiler" / package_path
        export_root = directory / f"{name}-native-export"
        matches = tuple(export_root.rglob(Path(export_name).name))
        identity = _one_step(steps, f"{name}-native-package-identity")
        if (
            len(matches) != 1
            or identity.get("outcome") != "verified"
            or identity.get("package_path") != package_path
            or identity.get("export_name") != export_name
        ):
            raise ValueError(f"proof receipt is missing {name} native export")
        exported = matches[0]
        payload = exported.read_bytes()
        digest = sha256(payload).hexdigest()
        promotions = [
            row for row in steps if row.get("name") == f"{name}-native-export-promotion"
        ]
        if manifest.get("durable_receipts") is True and not promotions:
            raise ValueError("durable proof export has no promotion receipt")
        if promotions:
            from devtools.checks.artifact_promotion import verify_promoted_artifact

            if len(promotions) != 1:
                raise ValueError("proof export has duplicate promotion receipts")
            promotion = promotions[0]
            guard = _one_step(steps, f"{name}-native-export")
            inventory = promotion.get("artifacts")
            relative = exported.relative_to(directory).as_posix()
            if (
                promotion.get("outcome") != "verified"
                or promotion.get("source") != source
                or promotion.get("command") != guard.get("command")
                or guard.get("outcome") != "completed"
                or guard.get("child_returncode") != 0
                or guard.get("cleanup_confirmed") is not True
                or guard.get("git_source_before") != source
                or guard.get("git_source_after") != source
                or not is_object_list(inventory)
                or sum(
                    1
                    for raw in inventory
                    if (row := string_keyed_mapping(raw)) is not None
                    and row.get("path") == relative
                    and row.get("sha256") == digest
                )
                != 1
            ):
                raise ValueError("proof export promotion does not match its guard")
            verify_promoted_artifact(directory, relative, digest)
        if payload != package.read_bytes() or identity.get("artifact_sha256") != digest:
            raise ValueError(f"proof export {name} differs from its packaged source")
        export_rows.append(
            {
                "name": name,
                "export_name": export_name,
                "package_path": package_path,
                "path": exported.relative_to(directory).as_posix(),
                "sha256": digest,
            }
        )
        artifact_paths.append(exported)
    observed_export_names = {str(row["name"]) for row in export_rows}
    if observed_export_names != expected_export_names or len(export_rows) != len(
        expected_export_names
    ):
        raise ValueError("proof receipt has a duplicate or missing native export")
    artifact_paths.extend(
        (directory / "proofs.json", directory / "isabelle-version.json")
    )
    artifacts = _unique_artifacts(directory, artifact_paths)
    return {
        "source": dict(source),
        "scope": "full",
        "roots": list(roots),
        "session_inventory": list(inventory),
        "isabelle_version": isabelle_version,
        "exports": export_rows,
        "artifacts": artifacts,
    }


def _origin_store(repository: Path, *, create: bool) -> Path:
    from devtools.checks.durable_receipts import (
        durable_receipt_root,
        require_private_store,
    )

    root = require_private_store(durable_receipt_root(repository), repository)
    _ordinary_directory(root)
    path = root / "lane-origins"
    if create and not path.exists():
        path.mkdir(mode=_STORE_MODE)
    _ordinary_directory(path, mode=_STORE_MODE)
    return path


def _write_origin(repository: Path, run: Path, origin: Mapping[str, object]) -> None:
    from devtools.checks.durable_receipts import write_durable_receipt

    store = _origin_store(repository, create=True)
    payload = (
        json.dumps(dict(origin), sort_keys=True, separators=(",", ":")) + "\n"
    ).encode()
    write_durable_receipt(store / f"{run.name}.json", payload, repository)


def issue_lane_origin(
    repository: Path,
    run_directory: Path,
    lane: str,
    *,
    owner: EvidenceRun | None = None,
) -> None:
    """Seal a complete receipt only after its detached acceptance checkout retired."""
    if lane not in {"python", "proofs"}:
        raise ValueError("unknown release lane")
    repo = repository.resolve(strict=True)
    directory = _trusted_run_directory(run_directory, repo)
    manifest_bytes, manifest = _read_manifest(directory)
    if lane == "python" and (
        owner is not None or _contract(manifest, lane).get("pytest_mode") == "bounded"
    ):
        if (
            owner is None
            or not owner.closed
            or owner.path != directory
            or owner.evidence_mode != "acceptance"
            or manifest_bytes != (json.dumps(owner.manifest, indent=2) + "\n").encode()
        ):
            raise ValueError("bounded acceptance must match the live runner manifest")
    source = _clean_source(manifest, repo)
    validation = (
        _validate_python(directory, repo, manifest)
        if lane == "python"
        else _validate_proofs(directory, repo, manifest)
    )
    origin = {
        "schema": _ORIGIN_SCHEMA,
        "lane": lane,
        "run_directory": directory.name,
        "manifest_sha256": sha256(manifest_bytes).hexdigest(),
        "source": dict(source),
        "validation": validation,
    }
    _write_origin(repo, directory, origin)


def load_lane_receipt(directory: Path, repository: Path, lane: str) -> _Receipt:
    """Read a receipt only after checking its origin, inputs and artifacts."""
    repo = repository.resolve(strict=True)
    run = _trusted_run_directory(directory, repo)
    store = _origin_store(repo, create=False)
    origin_path = store / f"{run.name}.json"
    info = origin_path.lstat()
    if (
        not stat.S_ISREG(info.st_mode)
        or info.st_uid != os.geteuid()
        or stat.S_IMODE(info.st_mode) != _FILE_MODE
    ):
        raise ValueError("runner-owned lane origin is missing or unsafe")
    origin_bytes = origin_path.read_bytes()
    origin = string_keyed_mapping(json.loads(origin_bytes))
    if origin is None:
        raise ValueError("runner-owned lane origin is malformed")
    manifest_bytes, manifest = _read_manifest(run)
    source = _clean_source(manifest, repo)
    validation = string_keyed_mapping(origin.get("validation"))
    if (
        origin.get("schema") != _ORIGIN_SCHEMA
        or origin.get("lane") != lane
        or origin.get("run_directory") != run.name
        or origin.get("manifest_sha256") != sha256(manifest_bytes).hexdigest()
        or origin.get("source") != source
        or validation is None
        or validation.get("source") != source
    ):
        raise ValueError("receipt differs from its runner-issued origin")
    _contract(manifest, lane)
    artifacts = validation.get("artifacts")
    if not is_object_list(artifacts):
        raise ValueError("runner origin does not bind its validated artifacts")
    for row in artifacts:
        artifact = string_keyed_mapping(row)
        if artifact is None:
            raise ValueError("runner origin contains a malformed artifact binding")
        path = _safe_relative_file(run, artifact.get("path"))
        if file_sha256(path) != artifact.get("sha256") or _identity(
            path
        ) != artifact.get("file_identity"):
            raise ValueError("receipt artifact changed after validation")
    return _Receipt(run, lane, manifest, origin, validation)


def _compare_wheels_to_exports(python: _Receipt, proofs: _Receipt) -> None:
    from devtools.checks.installed_distribution import (
        verify_wheel_proof_payloads,
        wheel_file_identity,
    )
    from devtools.checks.release_export_catalog import release_exports

    python_validation = python.validation
    raw_wheels = string_keyed_mapping(python_validation.get("wheels"))
    proof_exports = proofs.validation.get("exports")
    if raw_wheels is None or not is_object_list(proof_exports):
        raise ValueError(
            "release receipts lack exact wheel or proof export inventories"
        )
    expected_exports = {item.name: item.package_path for item in release_exports()}
    wheel_records: list[tuple[Path, Mapping[str, object]]] = []
    for kind in ("native", "pure"):
        wheel = string_keyed_mapping(raw_wheels.get(kind))
        if wheel is None:
            raise ValueError("Python receipt has an incomplete tested wheel pair")
        path = _safe_relative_file(python.directory, wheel.get("path"))
        if file_sha256(path) != wheel.get("sha256") or list(
            wheel_file_identity(path)
        ) != wheel.get("file_identity"):
            raise ValueError(f"{kind} wheel changed after its acceptance lane")
        wheel_records.append((path, wheel))
    expected: dict[str, str] = {}
    observed_names: set[str] = set()
    for raw in proof_exports:
        item = string_keyed_mapping(raw)
        if item is None:
            raise ValueError("proof export receipt is malformed")
        export_path = _safe_relative_file(proofs.directory, item.get("path"))
        exported = export_path.read_bytes()
        if sha256(exported).hexdigest() != item.get("sha256"):
            raise ValueError("proof export digest differs from its runner origin")
        package_path = item.get("package_path")
        name = item.get("name")
        if (
            type(package_path) is not str
            or type(name) is not str
            or expected_exports.get(name) != package_path
            or name in observed_names
            or package_path.startswith("/")
            or ".." in PurePosixPath(package_path).parts
        ):
            raise ValueError("proof export has an unsafe package resource name")
        observed_names.add(name)
        if package_path in expected:
            raise ValueError("release exports repeat a packaged proof resource")
        expected[package_path] = sha256(exported).hexdigest()
    if observed_names != set(expected_exports):
        raise ValueError("proof receipt does not bind the complete native export set")
    for path, _wheel in wheel_records:
        verify_wheel_proof_payloads(path, expected)
        if file_sha256(path) != _wheel.get("sha256") or list(
            wheel_file_identity(path)
        ) != _wheel.get("file_identity"):
            raise ValueError("tested wheel changed while proof payloads were checked")


def join_release_lanes(
    run: EvidenceRun,
    repository: Path,
    python_directory: Path,
    proof_directory: Path,
) -> dict[str, object]:
    """Join only two locally issued, complete receipts for the current source."""
    from devtools.checks.validation_policy import evidence_limits

    repo = repository.resolve(strict=True)
    python = load_lane_receipt(python_directory, repo, "python")
    proofs = load_lane_receipt(proof_directory, repo, "proofs")
    left = python.manifest
    right = proofs.manifest
    source_left = string_keyed_mapping(left.get("git_source_before"))
    source_right = string_keyed_mapping(right.get("git_source_before"))
    if (
        source_left is None
        or source_left != source_right
        or left.get("tool_versions") != right.get("tool_versions")
        or left.get("limits") != right.get("limits")
        or left.get("validation_policy_version")
        != right.get("validation_policy_version")
        or left.get("execution_metrics_schema") != right.get("execution_metrics_schema")
        or left.get("limits") != evidence_limits()
        or python.validation.get("scope") != "full"
        or proofs.validation.get("scope") != "full"
    ):
        raise ValueError(
            "lane receipts do not match the exact source and policy inputs"
        )
    _compare_wheels_to_exports(python, proofs)
    current = git_source(repo).as_dict()
    if current.get("git_dirty") is not False or source_left != current:
        raise ValueError("lane source changed before release join")
    result: dict[str, object] = {
        "name": "release-lane-join",
        "outcome": "joined",
        "source": dict(source_left),
        "python_receipt": python.directory.name,
        "proof_receipt": proofs.directory.name,
        "python_manifest_sha256": python.origin["manifest_sha256"],
        "proof_manifest_sha256": proofs.origin["manifest_sha256"],
        "python_wheels": python.validation["wheels"],
        "proof_exports": proofs.validation["exports"],
    }
    final_source = git_source(repo).as_dict()
    if final_source != current or final_source.get("git_dirty") is not False:
        raise ValueError("lane source changed while finalizing release join")
    run.record(result)
    return result
