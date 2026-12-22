"""Validate release selections before opening an acceptance checkout."""

from __future__ import annotations

import os
from argparse import ArgumentParser, Namespace

from devtools.checks.pytest_policy import forbidden_environment_overrides


def validate_release_options(parser: ArgumentParser, options: Namespace) -> None:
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
    if options.suite in ("python", "join") and options.isabelle_cache is not None:
        parser.error("--isabelle-cache only applies to Isabelle validation")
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
