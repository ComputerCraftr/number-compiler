"""Run a single guarded Comma diagnostic stage with its own evidence."""

from __future__ import annotations

import sys
from typing import Literal

from devtools.checks.release import comma_release_export, execute, proofs
from devtools.runs import EvidenceRun
from number_compiler.sequences.comma.future_authority import GLOBAL_RELEASE_SESSION_ID

Stage = Literal["source", "kernel", "export", "installed"]
_SOURCE_SESSION = "Comma_Source_Clock_Partition"


def check_stage(run: EvidenceRun, stage: Stage, isabelle: str) -> bool:
    """Keep scoped source proof, release proof, and installed checks distinct."""
    if stage == "source":
        return proofs(run, isabelle, (_SOURCE_SESSION,))
    if stage == "installed":
        return execute(
            run,
            "comma-installed",
            (
                sys.executable,
                "-m",
                "devtools.checks.package_release",
                "--output-dir",
                str(run.path / "wheel"),
            ),
        )

    # A production-scoped check may not rebuild the retired proof chain.
    # Recheck the current source and native session before extracting any bytes.
    if not execute(
        run,
        "comma-release-source-audit",
        (
            sys.executable,
            "-m",
            "devtools.checks.isabelle_proof_index",
            "--require-comma-release-owner",
        ),
        acceptance=True,
    ):
        return False
    if not proofs(run, isabelle, (GLOBAL_RELEASE_SESSION_ID,), acceptance=True):
        return False
    return stage == "kernel" or comma_release_export(run, isabelle)
