"""Check a documentation-only revision against original, intact release lanes."""

from __future__ import annotations

import json
import platform
import shutil
import sys
from collections.abc import Mapping
from pathlib import Path

from devtools.checks.detached_release import supervisor_environment
from devtools.checks.isabelle_cache import active_isabelle_cache
from devtools.checks.isabelle_preflight import ProofExecute, proof_cache_preflight
from devtools.checks.proof_turn import Job, settings_digest
from devtools.checks.pyright_policy import node_executable, pyright_entrypoint
from devtools.checks.pytest_origin_runtime import runner_roots
from devtools.checks.pytest_shard_origin import canonical_digest, runtime_digest
from devtools.checks.release_budget import owned_scratch
from devtools.checks.test_run_evidence import file_sha256
from devtools.git_source import git_source
from devtools.runs import EvidenceRun
from number_compiler.arithmetic.contracts.input_validation import string_keyed_mapping


def stage_inputs(root: Path, lane: str, executable: str) -> dict[str, str]:
    """Bind external inputs in addition to the Git tree, policy and artifact seals."""
    env = supervisor_environment()
    cache = active_isabelle_cache()
    if cache and env.get("USER_HOME") == str(cache.home):
        del env["USER_HOME"]
    if owned_scratch(env.get("TMPDIR", "")):
        env["TMPDIR"] = "<owned-private-scratch>"
    elif env.get("TMPDIR") == "<owned-private-scratch>":
        raise ValueError("reserved scratch name")
    if lane == "proofs":
        if cache is None:
            return {}
        job = Job(root, cache.source.commit, Path(executable), cache.root, release=True)
        # Python and proof sessions have different launcher environments.
        return {"settings": settings_digest(job), "platform": platform.platform()}
    tools: dict[str, str] = {}
    for name in ("clang", "clang++", "clang-format", "clang-tidy", "git", "cc", "c++"):
        selected = shutil.which(name)
        if not selected:
            return {}
        tools[name] = selected
    node = node_executable()
    if not node:
        return {}
    try:
        pyright = pyright_entrypoint(root)
    except (OSError, RuntimeError, ValueError):
        return {}
    tools.update(node=str(node), pyright=str(pyright))
    runner, base = runner_roots()
    return {
        "platform": platform.platform(),
        "environment": canonical_digest(env),
        "runner": runtime_digest(runner),
        "base": runtime_digest(base),
        **{
            name: canonical_digest([path, file_sha256(Path(path).resolve(strict=True))])
            for name, path in tools.items()
        },
    }


def require_inputs(saved: object, observed: Mapping[str, str]) -> None:
    inputs = string_keyed_mapping(saved)
    if not inputs or not observed:
        raise ValueError("release stage identity unavailable")
    changed = sorted(
        k
        for k in inputs.keys() | observed.keys()
        if k not in inputs or k not in observed or inputs[k] != observed[k]
    )
    if changed:
        raise ValueError("release inputs changed: " + ", ".join(changed))


def check_documents(run: EvidenceRun, executable: str, execute: ProofExecute) -> bool:
    for name, module in (("docs", "docs_index"), ("policy", "repository_policy")):
        if not execute(
            run,
            name,
            (sys.executable, "-m", "devtools.checks." + module),
            acceptance=True,
        ):
            return False
    return proof_cache_preflight(run, executable, (), execute)


def join_documents(
    run: EvidenceRun, repository: Path, python: Path, proofs: Path, executable: str
) -> None:
    from devtools.checks.release_lane_evidence import (
        document_lane,
        record_verified_join,
        safe_relative_file,
    )
    from devtools.checks.shard_candidates import document_change

    left = document_lane(repository, python, "python")
    right = document_lane(repository, proofs, "proofs")
    from devtools.checks.release_lane_evidence import lane_step

    contract = lane_step(left.manifest, "release-lane-contract")
    proof_contract = lane_step(right.manifest, "release-lane-contract")
    step = lane_step(left.manifest, "bounded-shard-coverage")
    seal = string_keyed_mapping(
        json.loads(safe_relative_file(left.directory, step.get("seal")).read_bytes())
    )
    if not seal or seal.get("reuse_edges") != []:
        raise ValueError("original shard executions required")
    if lane_step(right.manifest, "isabelle-version-observation").get(
        "tool_versions"
    ) != lane_step(run.manifest, "isabelle-version-observation").get("tool_versions"):
        raise ValueError("Isabelle version mismatch")
    original = left.validation["source"]
    source = string_keyed_mapping(original)
    current = git_source(repository)
    if (
        source is None
        or current.dirty
        or not document_change(repository, str(source["git_commit"]), current.commit)
    ):
        raise ValueError("expected changes confined to eligible documentation")
    if right.validation["source"] != original:
        raise ValueError("original sources differ")
    require_inputs(
        contract.get("stage_inputs"), stage_inputs(run.root, "python", executable)
    )
    require_inputs(
        proof_contract.get("stage_inputs"), stage_inputs(run.root, "proofs", executable)
    )
    if left.manifest.get("tool_versions") != run.manifest.get("tool_versions"):
        raise ValueError("runner tool versions changed")
    run.record(
        {
            "name": "document-inputs",
            "outcome": "verified",
            "reused_from_commit": source["git_commit"],
            "lane_inputs": {
                name: canonical_digest(row["stage_inputs"])
                for name, row in (("python", contract), ("proofs", proof_contract))
            },
        }
    )
    record_verified_join(run, repository, left, right, current.as_dict())
