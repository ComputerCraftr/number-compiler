"""Opt-in bounded phase timing for serial runs and isolated pytest workers.

The shared release runner loads this plugin and selects a fresh output path.
No runtime is cached; timings are observations, not alternate timeout settings.
"""

from __future__ import annotations

import cProfile
import json
from pathlib import Path
from time import perf_counter
from typing import BinaryIO

import pytest

# Absolute ceiling. The effective record allowance is narrowed to the collected
# selection when pytest finishes collection.
_RECORD_SAFETY_LIMIT = 65536
_BYTE_LIMIT = 8 * 1024 * 1024
_FAILURE_TEXT_LIMIT = 8192
_JSON_LINE_ENCODER = json.JSONEncoder(separators=(",", ":"))


def _encode_record(record: dict[str, object]) -> bytes:
    return (_JSON_LINE_ENCODER.encode(record) + "\n").encode("utf-8")


def _bounded_longrepr(value: object, limit: int) -> tuple[str, bool]:
    """Keep a useful UTF-8-safe exception excerpt within one record budget."""
    text = str(value)
    encoded = text.encode("utf-8")
    if len(encoded) <= limit:
        return text, False
    suffix = b"\n...[longrepr truncated]"
    if limit < len(suffix):
        return suffix[:limit].decode("ascii"), True
    prefix = encoded[: limit - len(suffix)].decode("utf-8", errors="ignore")
    return prefix + suffix.decode("ascii"), True


class PhaseTiming:
    def __init__(
        self,
        path: Path,
        profile_path: Path | None = None,
        *,
        record_safety_limit: int = _RECORD_SAFETY_LIMIT,
        byte_limit: int = _BYTE_LIMIT,
        failure_text_limit: int = _FAILURE_TEXT_LIMIT,
    ) -> None:
        for name, value in (
            ("record safety limit", record_safety_limit),
            ("byte limit", byte_limit),
            ("failure text limit", failure_text_limit),
        ):
            if type(value) is not int or value < 1:
                raise ValueError(f"{name} must be a positive exact integer")
        self.stream: BinaryIO = path.open("xb")
        self.records = 0
        self.bytes = 0
        self.truncated = False
        self.closed = False
        self.collection_started = 0.0
        self.record_safety_limit = record_safety_limit
        self.record_limit = self.record_safety_limit
        self.byte_limit = byte_limit
        self.failure_text_limit = failure_text_limit
        self.profile_path = profile_path
        self.profiler = None if profile_path is None else cProfile.Profile()
        if self.profiler is not None:
            self.profiler.enable()

    def _write(self, encoded: bytes) -> None:
        self.stream.write(encoded)
        self.stream.flush()
        self.bytes += len(encoded)

    def pytest_collection(self) -> None:
        self.collection_started = perf_counter()

    def pytest_collection_finish(self, session: pytest.Session) -> None:
        # A normal pytest item emits setup, call, and teardown reports. Keep
        # room for the collection and session-finish records plus the existing
        # truncation marker reserve, while retaining an absolute safety ceiling
        # for retries or unusual reporters.
        selection_allowance = 3 * len(session.items) + 3
        self.record_limit = min(self.record_safety_limit, selection_allowance)
        self._write(
            _encode_record(
                {
                    "phase": "collection",
                    "seconds": round(perf_counter() - self.collection_started, 9),
                    "selected_items": len(session.items),
                }
            )
        )
        self.records += 1

    def pytest_runtest_logreport(self, report: pytest.TestReport) -> None:
        if self.truncated:
            return
        record: dict[str, object] = {
            "nodeid": report.nodeid,
            "phase": report.when,
            "outcome": report.outcome,
            # Retain nanosecond resolution without float artifact digits.
            "seconds": round(report.duration, 9),
        }
        if report.outcome == "failed":
            longrepr, truncated = _bounded_longrepr(
                report.longrepr, self.failure_text_limit
            )
            record["failure_longrepr"] = longrepr
            record["failure_longrepr_truncated"] = truncated
        encoded = _encode_record(record)
        if (
            self.records >= self.record_limit - 2
            or self.bytes + len(encoded) + 256 > self.byte_limit
        ):
            self.truncated = True
            self._write(
                _encode_record({"status": "truncated", "records": self.records})
            )
            return
        self._write(encoded)
        self.records += 1

    def pytest_sessionfinish(self, exitstatus: int) -> None:
        self._write(
            _encode_record(
                {
                    "status": "finished",
                    "exitstatus": int(exitstatus),
                    "records": self.records,
                    "truncated": self.truncated,
                }
            )
        )

    def pytest_unconfigure(self) -> None:
        if not self.closed:
            if self.profiler is not None:
                self.profiler.disable()
                assert self.profile_path is not None
                self.profiler.dump_stats(str(self.profile_path))
            self.stream.close()
            self.closed = True


def phase_summary(path: Path) -> dict[str, object]:
    """Summarize timing records, retaining incomplete evidence after a kill."""
    phases: dict[str, list[float]] = {}
    per_node: dict[str, float] = {}
    failure_reports: list[dict[str, object]] = []
    failure_report_count = 0
    failure_summary_truncated = False
    finished = False
    exitstatus: int | None = None
    selected_items: int | None = None
    truncated = False
    if path.is_file():
        for line in path.read_text(encoding="utf-8").splitlines():
            try:
                row = json.loads(line)
            except json.JSONDecodeError:
                continue
            phase = row.get("phase")
            seconds = row.get("seconds")
            if row.get("outcome") == "failed":
                failure_report_count += 1
                failure_longrepr = row.get("failure_longrepr")
                excerpt_truncated = row.get("failure_longrepr_truncated") is True
                if isinstance(failure_longrepr, str):
                    encoded_excerpt = failure_longrepr.encode("utf-8")
                    if len(encoded_excerpt) > 2048:
                        failure_longrepr = encoded_excerpt[:2048].decode(
                            "utf-8", errors="ignore"
                        )
                        excerpt_truncated = True
                else:
                    failure_longrepr = None
                if len(failure_reports) < 20:
                    failure_reports.append(
                        {
                            "nodeid": row.get("nodeid"),
                            "phase": phase,
                            "outcome": "failed",
                            "failure_longrepr_excerpt": failure_longrepr,
                            "failure_longrepr_truncated": excerpt_truncated,
                        }
                    )
                else:
                    failure_summary_truncated = True
                failure_summary_truncated |= excerpt_truncated
            if isinstance(phase, str) and type(seconds) in (int, float):
                phases.setdefault(phase, []).append(float(seconds))
                if phase == "collection":
                    count = row.get("selected_items")
                    selected_items = count if type(count) is int else None
                nodeid = row.get("nodeid")
                if isinstance(nodeid, str):
                    per_node[nodeid] = per_node.get(nodeid, 0.0) + float(seconds)
            if row.get("status") == "finished":
                finished = True
                status = row.get("exitstatus")
                exitstatus = status if type(status) is int else None
            if row.get("status") == "truncated":
                truncated = True
    summary = {
        name: {
            "count": len(values),
            "total_seconds": sum(values),
            "max_seconds": max(values, default=0.0),
        }
        for name, values in phases.items()
    }
    test_phases = {
        name: data
        for name, data in summary.items()
        if name in {"setup", "call", "teardown"}
    }
    return {
        "phases": summary,
        "test_phase_totals": test_phases,
        "slowest_test_nodes": [
            {"nodeid": nodeid, "seconds": seconds}
            for nodeid, seconds in sorted(
                per_node.items(), key=lambda item: (-item[1], item[0])
            )[:20]
        ],
        "failure_report_count": failure_report_count,
        "failure_reports": failure_reports,
        "failure_reports_truncated": failure_summary_truncated,
        "truncated": truncated,
        "complete": finished and not truncated and "collection" in phases,
        "selected_items": selected_items,
        "pytest_exitstatus": exitstatus,
    }


def pytest_addoption(parser: pytest.Parser) -> None:
    parser.addoption("--timing-output", help="New bounded diagnostic JSONL file")
    parser.addoption("--profile-output", help="Optional cProfile diagnostic output")


def pytest_configure(config: pytest.Config) -> None:
    path = config.getoption("timing_output")
    if path is None:
        return
    if type(path) is not str:
        raise TypeError("timing output requires a filesystem path")
    profile = config.getoption("profile_output")
    config.pluginmanager.register(
        PhaseTiming(Path(path), None if profile is None else Path(profile)),
        "bounded-phase-timing",
    )
