"""Run a single guarded Comma diagnostic stage with its own evidence."""

from __future__ import annotations

import sys
from typing import Literal

from devtools.checks.release import comma_release_export, execute, proofs
from devtools.runs import EvidenceRun
from number_compiler.sequences.comma.source_entry_receipt import SOURCE_ENTRY_SESSION

Stage = Literal["source", "kernel", "export", "installed", "release"]
_SOURCE_SESSION = "Comma_Symbolic_Source_Live_Cycle_Assembly"


def check_stage(run: EvidenceRun, stage: Stage, isabelle: str) -> bool:
    """Run a diagnostic stage or the Comma cutover gates in dependency order."""
    if stage == "source":
        return proofs(run, isabelle, (_SOURCE_SESSION,))
    if stage != "installed":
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
        if not proofs(run, isabelle, (SOURCE_ENTRY_SESSION,), acceptance=True):
            return False
        if stage == "kernel":
            return True
        if not comma_release_export(run, isabelle):
            return False
        if stage == "export":
            return True
    return execute(
        run,
        "comma-installed",
        (
            sys.executable,
            "-m",
            "devtools.checks.package_release",
            "--output-dir",
            str(run.path / "wheel"),
            *(
                ("--source-cycle-native-export", str(run.path / "comma-native-export"))
                if stage == "release"
                else ()
            ),
        ),
        acceptance=stage == "release",
    )
