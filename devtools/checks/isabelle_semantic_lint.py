"""Check a warm affected session with Isabelle2026's pinned AFP mandatory bundle."""

import argparse
import hashlib
import json
from pathlib import Path

from devtools.checks.isabelle_preflight import proof_build_command
from devtools.checks.isabelle_registry import discover_sessions
from devtools.checks.isabelle_session_inventory import (
    ISABELLE_TOOL_ENVIRONMENT,
    isabelle_environment_command,
)
from devtools.checks.process_guard import run_guarded
from devtools.checks.validation_policy import ISABELLE_OPTIONS
from devtools.paths import isabelle_root
from devtools.runs import run_reported

REVISION = "146d9fc0bbd304dd6f15fdb607331f7d81e92723"
SOURCE_SHA256 = "49ab1295b4daa9e2e877475f29ff82d54eebcc49023ebd1e27fb8c6920c85b64"
BUNDLE = ("-o", "lint_bundles=afp_mandatory")
MANDATORY = frozenset(
    {
        "bad_style_command",
        "counter_example_finder",
        "global_attribute_on_unnamed_lemma",
        "proof_finder",
        "simplifier_isar_initial_method",
        "smt_oracle",
        "unfinished_proof",
    }
)


def verify_component(component: Path) -> None:
    """Bind sorted relative file names and exact contents to the pinned release."""
    digest = hashlib.sha256()
    paths = (
        p
        for kind in ("src", "etc")
        for p in (component / kind).rglob("*")
        if p.is_file()
    )
    for path in sorted(paths):
        digest.update(path.relative_to(component).as_posix().encode() + b"\0")
        digest.update(hashlib.sha256(path.read_bytes()).digest())
    if digest.hexdigest() != SOURCE_SHA256:
        raise ValueError(f"unexpected Isabelle linter sources for {REVISION}")


def verify_report(report: Path, theories: set[str], log: str, status: int) -> int:
    """Require snapshots for every registered theory, including clean ones."""
    rows = json.loads(report.read_bytes())["reports"]
    if (
        not theories
        or len(rows) != len(theories)
        or {row["theory"] for row in rows} != theories
    ):
        raise ValueError("incomplete or duplicated theory reports")
    if " missing" in log or any(
        line.startswith(("Running ", "Building ")) for line in log.splitlines()
    ):
        raise ValueError("missing snapshot or unexpected rebuild")
    findings = 0
    for row in rows:
        if not isinstance(row["results"], list):
            raise ValueError("invalid linter results")
        for finding in row["results"]:
            if finding["name"] not in MANDATORY or finding["severity"] != "error":
                raise ValueError("unexpected linter rule or severity")
            print(row["theory"], finding["startPosition"], finding["name"])
            findings += 1
    if status != int(bool(findings)):
        raise ValueError("linter exit disagrees with report")
    return status


def check_session(executable: str, session: str, output: Path) -> int:
    root = isabelle_root()
    selected = next((s for s in discover_sessions(root) if s.name == session), None)
    if selected is None:
        raise ValueError("unregistered proof session")
    output.mkdir(parents=True, exist_ok=False)

    def invoke(label: str, cmd: tuple[str, ...]) -> tuple[int, str]:
        log = output / f"{label}.log"
        run = run_guarded(cmd, output=log, timeout=60)
        print(label, run.outcome, run.elapsed_seconds)
        if not run.cleanup_confirmed or not (
            (run.outcome == "completed" and run.child_returncode == 0)
            or (
                label == "lint"
                and run.outcome == "child_failed"
                and run.child_returncode == 1
            )
        ):
            raise ValueError(f"failed {label}, see {log}")
        return run.child_returncode, log.read_text()

    _, home = invoke("component", (executable, "getenv", "-b", "LINTER_HOME"))
    if not home.strip():
        raise ValueError("missing Isabelle linter component")
    verify_component(Path(home.strip()))

    def lint(*args: str) -> tuple[str, ...]:
        return isabelle_environment_command(
            executable, ISABELLE_TOOL_ENVIRONMENT, ("lint", *BUNDLE, *args)
        )

    _, rules = invoke("rules", lint("-l"))
    if rules.strip().split(", ") != sorted(MANDATORY):
        raise ValueError("unexpected AFP mandatory rules")
    selection = ("-d", str(root), session)
    invoke("fresh", proof_build_command(executable, selection, no_build=True))
    report = output / "lint.json"
    options = tuple(token for option in ISABELLE_OPTIONS for token in ("-o", option))
    status, log = invoke(
        "lint",
        lint(
            "-V",
            "-v",
            "-j",
            "1",
            "-f",
            "error",
            "-r",
            "json",
            "-O",
            str(report),
            *options,
            *selection,
        ),
    )
    return verify_report(
        report, {f"{session}.{name}" for name in selected.theories}, log, status
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("session")
    parser.add_argument("--isabelle", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    return check_session(args.isabelle, args.session, args.output)


if __name__ == "__main__":
    raise SystemExit(run_reported(main))
