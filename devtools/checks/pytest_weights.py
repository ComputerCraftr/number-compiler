"""Scheduling hints from previous guarded pytest phase logs."""

from __future__ import annotations

import json
from collections import defaultdict
from collections.abc import Iterable, Mapping
from pathlib import Path
from statistics import median_low

from devtools.checks.validation_policy import PYTHON_TEST_SECONDS
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list,
    string_keyed_mapping,
)

_MAX_RUNS = 4
_MAX_PHASE_BYTES = 8 * 1024**2
_MICROSECONDS = 1_000_000
_PHASES = ("setup", "call", "teardown")


def phase_weights(path: Path, selected: set[str]) -> dict[str, int]:
    """Read complete setup/call/teardown triples even in interrupted runs."""
    if path.stat().st_size > _MAX_PHASE_BYTES:
        return {}
    weights: dict[str, int] = {}
    current: str | None = None
    total = 0.0
    next_phase = 0
    with path.open(encoding="utf-8") as stream:
        for line in stream:
            try:
                row = string_keyed_mapping(json.loads(line))
            except ValueError:
                row = None
            if row is None:
                current = None
                continue
            node, phase, seconds = (
                row.get("nodeid"),
                row.get("phase"),
                row.get("seconds"),
            )
            if (
                type(node) is not str
                or node not in selected
                or not isinstance(seconds, (int, float))
                or isinstance(seconds, bool)
                or not 0 <= seconds <= PYTHON_TEST_SECONDS
            ):
                current = None
                continue
            if phase == "setup":
                current, total, next_phase = node, float(seconds), 1
            elif node == current and phase == _PHASES[next_phase]:
                total += seconds
                if phase == "teardown":
                    weights[node] = max(1, round(total * _MICROSECONDS))
                    current = None
                else:
                    next_phase += 1
            else:
                current = None
    return weights


def _candidates(parent: Path, current: Path, prefer_release: bool) -> Iterable[Path]:
    entries: list[tuple[bool, int, Path]] = []
    for entry in parent.iterdir():
        if entry == current:
            continue
        try:
            modified = (entry / "manifest.json").stat().st_mtime_ns
        except OSError:
            continue
        full_collection = prefer_release and any(
            (entry / lane / "collection" / "nodes.json").is_file()
            for lane in ("all-workers", "bounded")
        )
        entries.append((not full_collection, -modified, entry))
    for _, _, entry in sorted(entries)[:32]:
        yield entry


def _prior_source(path: Path) -> str | None:
    manifest = string_keyed_mapping(json.loads((path / "manifest.json").read_text()))
    if manifest is None or manifest.get("git_identity_unchanged") is not True:
        return None
    before = string_keyed_mapping(manifest.get("git_source_before"))
    if before is not None and isinstance(commit := before.get("git_commit"), str):
        return commit
    return None


def _timeout_weights(path: Path, selected: set[str]) -> dict[str, int]:
    """Use the watchdog's active node as an estimate when a call had no end record."""
    result: dict[str, int] = {}
    for report_path in sorted(path.glob("*.json")):
        report = string_keyed_mapping(json.loads(report_path.read_text()))
        if report is None or report.get("process_outcome") not in (
            "test_timeout",
            "timeout",
        ):
            continue
        active = string_keyed_mapping(report.get("active_test_at_termination"))
        if active is not None and report.get("timeout_seconds") == PYTHON_TEST_SECONDS:
            node = active.get("nodeid")
            if isinstance(node, str) and node in selected:
                result[node] = PYTHON_TEST_SECONDS * _MICROSECONDS
        markers = report.get("worker_active_paths")
        if report.get("process_outcome") == "test_timeout" and is_object_list(markers):
            for marker_path in markers:
                if not isinstance(marker_path, str):
                    continue
                marker = Path(marker_path)
                if not marker.is_relative_to(path) or not marker.is_file():
                    continue
                row = string_keyed_mapping(json.loads(marker.read_text()))
                node = None if row is None else row.get("nodeid")
                if (
                    isinstance(node, str)
                    and node in selected
                    and f"test {node!r} exceeded" in str(report.get("detail"))
                ):
                    result[node] = PYTHON_TEST_SECONDS * _MICROSECONDS
    return result


def load_weights(
    current: Path,
    selected: set[str],
    hints: tuple[Path, ...],
    *,
    prefer_release: bool = False,
) -> tuple[dict[str, int], list[dict[str, object]]]:
    """Use the first complete observation of each node from recorded inputs."""
    weights: dict[str, int] = {}
    receipts: list[dict[str, object]] = []
    for path in hints or _candidates(current.parent, current, prefer_release):
        path = path.resolve()
        try:
            commit = _prior_source(path)
            if commit is None:
                continue
            rows = _timeout_weights(path, selected)
            for phase_file in sorted(
                (
                    *path.glob("*.phases.jsonl"),
                    *path.glob("*-workers/*/*.phases.jsonl"),
                    *path.glob("bounded/*-attempt/all.phases.jsonl"),
                )
            ):
                rows.update(phase_weights(phase_file, selected - rows.keys()))
        except (OSError, ValueError):
            if hints:
                raise
            continue
        fresh = rows.keys() - weights.keys()
        if fresh:
            weights.update((node, rows[node]) for node in fresh)
            receipts.append({"path": str(path), "commit": commit, "nodes": len(fresh)})
        if len(receipts) >= _MAX_RUNS or len(weights) == len(selected):
            break
    return weights, receipts


def estimates(nodes: tuple[str, ...], weights: Mapping[str, int]) -> dict[str, int]:
    """Estimate a new case from its file peers or the observed suite median."""
    by_file: dict[str, list[int]] = defaultdict(list)
    for node in nodes:
        if node in weights:
            by_file[node.partition("::")[0]].append(weights[node])
    medians = {file: median_low(values) for file, values in by_file.items()}
    typical = median_low(tuple(weights.values())) if weights else 1
    return {
        node: weights.get(node, medians.get(node.partition("::")[0], typical))
        for node in nodes
    }


def read_weights(path: Path) -> dict[str, int]:
    raw = string_keyed_mapping(json.loads(path.read_text()))
    if raw is None:
        raise ValueError("invalid worker scheduling weights")
    weights: dict[str, int] = {}
    for node, weight in raw.items():
        if type(weight) is not int or weight < 1:
            raise ValueError("worker scheduling weight must be a positive integer")
        weights[node] = weight
    return weights
