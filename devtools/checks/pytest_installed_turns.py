"""Bind bounded pytest attempts to both builds in one live acceptance run."""

from __future__ import annotations

import os
import sys
from collections.abc import Callable, Mapping
from pathlib import Path

from devtools.checks.pytest_resume_execution import (
    python_installation_root,
    turn_environment,
)
from devtools.checks.pytest_shard_origin import OriginContext, capture_origin_context
from devtools.checks.release_lane_evidence import validate_package_guard
from devtools.git_source import git_source
from devtools.runs import EvidenceRun, tool_versions
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list,
    string_keyed_mapping,
)


def package_guard_steps(run: EvidenceRun) -> tuple[Mapping[str, object], ...]:
    if run.closed or run.evidence_mode != "acceptance":
        raise ValueError("bounded turns require an active acceptance run")
    source = git_source(run.root).as_dict()
    steps = run.manifest["steps"]
    if not is_object_list(steps) or source != run.manifest["git_source_before"]:
        raise ValueError("acceptance source or step inventory changed")
    rows: list[Mapping[str, object]] = []
    for kind in ("native", "pure"):
        matches = [
            row
            for item in steps
            if (row := string_keyed_mapping(item)) is not None
            and row.get("name") == f"package-{kind}"
        ]
        if len(matches) != 1:
            raise ValueError(f"expected one successful {kind} package build")
        promotions = [
            row
            for item in steps
            if (row := string_keyed_mapping(item)) is not None
            and row.get("name") == f"package-{kind}-promotion"
        ]
        if len(promotions) > 1:
            raise ValueError(f"duplicate {kind} package promotions")
        validate_package_guard(
            run.path, kind, matches[0], source, promotions[0] if promotions else None
        )
        rows.append(matches[0])
    return tuple(rows)


def installed_context(
    run: EvidenceRun,
    wheels: tuple[Path, Path],
    *,
    directory: Path,
    durable: bool = False,
) -> OriginContext:
    """Called by the verified wheel owner while native staging is active."""
    package_guard_steps(run)
    roots = {
        "runner": Path(sys.prefix).resolve(strict=True),
        "toolchain": python_installation_root(Path(sys.base_prefix)),
    }
    for kind, wheel, key in zip(
        ("native", "pure"),
        wheels,
        ("NUMBER_COMPILER_INSTALLED_PYTHON", "NUMBER_COMPILER_INSTALLED_PURE_PYTHON"),
        strict=True,
    ):
        package = run.path / f"package-{kind}" / "checks" / "package_release"
        roots[kind] = package / "installed" / "environment"
        if run.durable:
            steps = run.manifest["steps"]
            if not is_object_list(steps):
                raise ValueError("invalid package step inventory")
            promotions = [
                row
                for item in steps
                if (row := string_keyed_mapping(item)) is not None
                and row.get("name") == f"package-{kind}-promotion"
            ]
            if len(promotions) != 1 or not isinstance(
                promotions[0].get("scratch_destination"), str
            ):
                raise ValueError(f"missing {kind} scratch package provenance")
            roots[kind] = (
                Path(str(promotions[0]["scratch_destination"]))
                / "checks"
                / "package_release"
                / "installed"
                / "environment"
            )
        if wheel.parent != package or os.environ.get(key) != str(
            roots[kind] / "bin/python"
        ):
            raise ValueError(f"foreign {kind} installation")
    if os.environ.get("NUMBER_COMPILER_INSTALLED_COLLATZ_PYTHON") != os.environ.get(
        "NUMBER_COMPILER_INSTALLED_PYTHON"
    ):
        raise ValueError("foreign Collatz interpreter")
    return capture_origin_context(
        run.root,
        directory,
        wheels=wheels,
        runtime_roots=roots,
        tool_versions=tool_versions(run.root),
        base_environment=turn_environment(run.root, {}),
        durable=durable,
        durable_run=run if durable else None,
    )


def run_installed_probe(run: EvidenceRun, weights: Mapping[str, int]) -> None:
    """Exercise collection, a real assigned shard and a warm verified resume.

    The runner deliberately stops before the second shard. This checks the
    installed handoff and cannot produce a full Python lane receipt.
    """
    from devtools.checks.acceptance_native import acceptance_native
    from devtools.checks.pytest_resume_runner import run_resumable_coverage
    from devtools.checks.release import execute

    class BoundaryReached(Exception):
        pass

    def check(wheels: tuple[Path, Path]) -> None:
        directory = run.path / "bounded"
        directory.mkdir(mode=0o700)
        context = installed_context(run, wheels, directory=directory)
        completed: list[str] = []

        def stop(name: str) -> None:
            completed.append(name)
            run.record({"name": name, "outcome": "verified"})
            if name != "collection":
                raise BoundaryReached

        try:
            run_resumable_coverage(
                context, environment={}, weights=weights, on_turn=stop
            )
        except BoundaryReached:
            pass
        if len(completed) != 2 or completed[0] != "collection":
            raise ValueError("expected one collection and one bounded worker")
        from devtools.checks.pytest_shard_origin import (
            verify_collection_origin,
            verify_plan_origin,
            verify_shard_origin,
        )

        context = installed_context(run, wheels, directory=directory)
        nodes = directory / "collection" / "nodes.json"
        verify_collection_origin(context, nodes)
        plan = verify_plan_origin(context, nodes, directory / "plan.json")
        if plan[0].name != completed[1]:
            raise ValueError("warm resume selected a different worker")
        verify_shard_origin(context, directory / (completed[1] + "-attempt"), plan[0])
        run.record(
            {
                "name": "warm-origin-check",
                "outcome": "verified",
                "count": len(plan[0].nodes),
            }
        )

    with acceptance_native(
        run, execute, enabled=True, installed_pair=True, on_installed=check
    ) as ready:
        if not ready:
            raise ValueError("failed to prepare installed wheel pair")


def run_source_unit(
    run: EvidenceRun,
    execute: Callable[..., bool],
    workers: int,
    timings: tuple[Path, ...],
) -> bool:
    """Run the source unit partition under one collection-inclusive guard."""
    from devtools.checks.pytest_commands import SOURCE_UNIT_MARK
    from devtools.checks.pytest_plan import run_pytest_workers
    from devtools.checks.validation_policy import PYTHON_SUITE

    return run_pytest_workers(
        run,
        "source-unit",
        ("tests",),
        SOURCE_UNIT_MARK,
        workers,
        PYTHON_SUITE,
        True,
        execute=execute,
        timings=timings,
    )


def bounded_python_lane(
    run: EvidenceRun,
    execute: Callable[..., bool],
    workers: int,
    timings: tuple[Path, ...],
    on_turn: Callable[[str], None] | None,
    prior_runs: tuple[Path, ...] = (),
) -> bool:
    """Keep both installations live until every planned result has been sealed."""
    from devtools.checks.acceptance_native import acceptance_native
    from devtools.checks.bounded_release_evidence import (
        validate_bounded_release,
    )
    from devtools.checks.pytest_commands import UNIT_MARK
    from devtools.checks.pytest_plan import run_pytest_workers
    from devtools.checks.pytest_resume_runner import run_bounded_attempts
    from devtools.checks.pytest_shard_origin import check_origin_current
    from devtools.checks.pytest_weights import load_weights
    from devtools.checks.seal_supervisor import supervised_seal
    from devtools.checks.validation_policy import PYTHON_SUITE

    def weights(selected: set[str]) -> Mapping[str, int]:
        measured, inputs = load_weights(
            run.path, selected, timings, prefer_release=True
        )
        run.record(
            {
                "name": "bounded-scheduling",
                "outcome": "planned",
                "inputs": inputs,
                "reuse_enabled": bool(prior_runs),
                "candidate_count": len(prior_runs),
            }
        )
        return measured

    def boundary(name: str) -> None:
        run.record({"name": name, "outcome": "verified"})
        print(f"{name}: verified", flush=True)
        if on_turn is not None:
            on_turn(name)

    def check(wheels: tuple[Path, Path]) -> None:
        directory = run.path / "bounded"
        run.ensure_durable_directory("bounded")
        context = installed_context(run, wheels, directory=directory, durable=True)
        if not run_pytest_workers(
            run,
            "unit",
            ("tests",),
            UNIT_MARK,
            workers,
            PYTHON_SUITE,
            True,
            execute=execute,
            timings=timings,
        ):
            raise ValueError("aggregate unit gate failed")
        if on_turn is not None:
            on_turn("unit")
        run_bounded_attempts(
            context,
            environment={},
            weights=weights,
            on_turn=boundary,
            prior_runs=prior_runs,
        )

        def record_retry(code: int) -> None:
            run.record(
                {
                    "name": "bounded-seal-child-retry",
                    "outcome": "retired",
                    "child_returncode": code,
                    "cleanup_confirmed": True,
                }
            )

        from devtools.checks.shard_reuse_inputs import prepare_shard_inputs

        prepare_shard_inputs(context)
        step = supervised_seal(context, on_retry=record_retry)
        check_origin_current(context)
        validate_bounded_release(
            run.path,
            step,
            context.source,
            {"native": context.wheels[0], "pure": context.wheels[1]},
            repository=context.repository,
        )
        run.record(step)

    if on_turn is not None:
        on_turn("package")
    with acceptance_native(
        run, execute, enabled=True, installed_pair=True, on_installed=check
    ) as ready:
        return ready
