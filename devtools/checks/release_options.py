"""Validate release selections before opening an acceptance checkout."""

from __future__ import annotations

import argparse
import os
import shutil
from argparse import ArgumentParser, Namespace
from pathlib import Path

from devtools.checks.pytest_policy import forbidden_environment_overrides
from devtools.checks.release_workers import MAX_WORKERS


def validate_release_options(parser: ArgumentParser, options: Namespace) -> None:
    if getattr(options, "reuse_python", ()) and not getattr(
        options, "bounded_shards", False
    ):
        parser.error("--reuse-python requires --bounded-shards")
    if getattr(options, "bounded_shards", False) and (
        options.suite != "python" or not options.acceptance
    ):
        parser.error("--bounded-shards requires --suite python --acceptance")
    if getattr(options, "landing_lock", None) is not None and (
        options.suite != "python"
        or not options.acceptance
        or options.python_turn_fd is not None
    ):
        parser.error(
            "--landing-lock requires standalone Python acceptance without an external turn controller"
        )
    turn_fd = getattr(options, "python_turn_fd", None)
    if turn_fd is not None and (
        options.suite != "python" or not options.acceptance or turn_fd < 3
    ):
        parser.error(
            "--python-turn-fd requires --suite python --acceptance and FD >= 3"
        )
    if options.junitxml is not None:
        parser.error("--junitxml is reserved for the worker plan")
    if options.workers is not None and options.suite not in (
        "all",
        "python",
        "unit",
        "p0",
        "exhaustive",
        "quality",
    ):
        parser.error("--workers is only valid for Python or quality suites")
    if options.timings and (
        options.suite not in ("all", "python", "unit", "p0", "exhaustive")
        or (options.suite in ("unit", "p0") and options.workers is None)
    ):
        parser.error("--timings requires a pytest worker plan")
    if options.profile and options.workers is not None:
        parser.error("--profile requires a serial selection")
    if options.comma_stage is not None:
        if options.select or options.session or options.unit_only:
            parser.error("Comma stages have fixed selections")
        if options.profile:
            os.environ["NUMBER_COMPILER_PROOF_PROGRESS"] = "detailed"
    if options.unit_only and options.suite != "unit":
        parser.error("--unit-only requires --suite unit")
    if (
        options.profile
        and options.comma_stage is None
        and (options.acceptance or options.suite not in ("unit", "p0"))
    ):
        parser.error("--profile is for development Python selections only")
    if options.suite in (
        "unit",
        "p0",
        "all",
        "python",
        "exhaustive",
        "serial-baseline",
    ):
        forbidden = forbidden_environment_overrides(os.environ)
        if forbidden:
            parser.error(
                "pytest environment overrides are disabled: " + ", ".join(forbidden)
            )
    if options.session and options.suite not in ("proofs", "proof-preflight", "all"):
        parser.error(
            "--session is only valid with --suite proofs, proof-preflight or all"
        )
    if options.select and options.suite in (
        "proofs",
        "proof-release",
        "proof-preflight",
        "python",
        "quality",
        "native-quality",
        "all",
        "serial-baseline",
    ):
        parser.error("--select applies only to unit, exhaustive, or P0 pytest suites")
    if options.session and options.suite == "all":
        parser.error("--session cannot narrow the aggregate --suite all proof build")
    if (
        options.suite in ("python", "proof-release", "proof-preflight", "join")
        and not options.acceptance
    ):
        parser.error("full release lanes require --acceptance")
    if options.suite == "proof-preflight" and options.isabelle_cache is None:
        parser.error("--suite proof-preflight requires --isabelle-cache")
    if (
        options.suite in ("python", "join")
        and options.isabelle_cache is not None
        and not getattr(options, "document_only", False)
    ):
        parser.error("--isabelle-cache only applies to Isabelle validation")
    if getattr(options, "document_only", False) and (
        options.suite != "join" or options.isabelle_cache is None
    ):
        parser.error("--document-only requires a cached acceptance join")
    if options.suite == "join":
        if options.python_receipt is None or options.proof_receipt is None:
            parser.error("--suite join requires both lane receipt directories")
        if (
            options.session
            or options.select
            or options.unit_only
            or options.profile
            or options.timings
            or options.workers is not None
        ):
            parser.error("--suite join accepts only its two receipt paths")
    elif options.python_receipt is not None or options.proof_receipt is not None:
        parser.error("lane receipts are only accepted by --suite join")


def release_parser(description: str | None) -> ArgumentParser:
    parser = argparse.ArgumentParser(description=description)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument(
        "--suite",
        choices=(
            "quality",
            "native-quality",
            "unit",
            "proofs",
            "proof-release",
            "proof-preflight",
            "python",
            "join",
            "p0",
            "all",
            "exhaustive",
            "serial-baseline",
        ),
    )
    mode.add_argument("--worker-plan", type=Path, help=argparse.SUPPRESS)
    parser.add_argument("--junitxml", type=Path, help=argparse.SUPPRESS)
    parser.add_argument(
        "--workers",
        type=int,
        choices=range(1, MAX_WORKERS + 1),
        help="maximum workers for guarded independent checks",
    )
    mode.add_argument(
        "--comma-stage", choices=("source", "kernel", "export", "installed", "release")
    )
    parser.add_argument(
        "--timings",
        type=Path,
        action="append",
        default=[],
        help="prior guarded run directory for worker scheduling hints",
    )
    parser.add_argument(
        "--bounded-shards",
        action="store_true",
        help="Run the full installed Python lane in independently guarded groups",
    )
    parser.add_argument(
        "--reuse-python",
        type=Path,
        action="append",
        default=[],
        help="Try a previously sealed Python lane for matching installed shards",
    )
    parser.add_argument(
        "--landing-lock",
        type=Path,
        help="Acquire the shared landing lease after mandatory source policy",
    )
    parser.add_argument("--output-dir", type=Path)
    parser.add_argument("--select", action="append", default=[])
    parser.add_argument(
        "--unit-only",
        action="store_true",
        help="Exclude validation-marked cases from selected unit runs",
    )
    parser.add_argument("--acceptance", action="store_true")
    parser.add_argument(
        "--expect-python",
        help="require this exact version of the invoking Python interpreter",
    )
    parser.add_argument(
        "--landing-cache",
        action="store_true",
        help="reserve stable release heaps for release preflight and slices",
    )
    parser.add_argument(
        "--isabelle-cache",
        type=Path,
        help="dedicated persistent Isabelle home and stable acceptance checkout",
    )
    parser.add_argument(
        "--profile",
        action="store_true",
        help="Profile Python calls or collect detailed Comma proof work",
    )
    parser.add_argument(
        "--isabelle",
        default=os.environ.get(
            "ISABELLE",
            shutil.which("isabelle") or "/Applications/Isabelle2026.app/bin/isabelle",
        ),
    )
    parser.add_argument("--session", action="append", default=[])
    parser.add_argument("--document-only", action="store_true")
    parser.add_argument("--python-receipt", type=Path)
    parser.add_argument("--proof-receipt", type=Path)
    parser.add_argument(
        "--python-turn-fd",
        type=int,
        help="duplex coordinator FD for opt-in pre-wheel Python quality turns",
    )
    return parser
