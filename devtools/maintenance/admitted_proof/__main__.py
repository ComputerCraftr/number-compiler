"""Run or independently validate a fixed operator-approved NC proof job.

Install this directory read-only outside the candidate and invoke its
__main__.py with an isolated, bytecode-disabled operator interpreter.
Dispatch owns admission, process isolation, deadlines and final teardown.
"""

from __future__ import annotations

import contextlib
import importlib.machinery
import json
import os
import sys
import time
from pathlib import Path
from typing import TYPE_CHECKING, Any


class InstalledModules:
    """Resolve only named top-level packages from pinned operator locations."""

    def __init__(self, directory: Path) -> None:
        self.locations = {"admitted_proof": str(directory.parent)}

    def find_spec(
        self, fullname: str, path: object = None, target: object = None
    ) -> importlib.machinery.ModuleSpec | None:
        if path is not None or fullname not in self.locations:
            return None
        return importlib.machinery.PathFinder.find_spec(
            fullname, [self.locations[fullname]]
        )


def main() -> None:
    if not sys.flags.isolated or not sys.dont_write_bytecode:
        raise ValueError("operator invocation requires -IB")
    if sys.argv[1:] not in (["run"], ["validate"]):
        raise ValueError("expected run or validate")
    deadline = time.monotonic() + 680
    validate = sys.argv[1] == "validate"
    os.umask(0o077)
    for key in tuple(os.environ):
        if key.startswith(("GIT_", "PYTHON")):
            del os.environ[key]
    os.environ.update(GIT_NO_REPLACE_OBJECTS="1", PYTHONDONTWRITEBYTECODE="1")
    installed = InstalledModules(Path(__file__).resolve().parent)
    sys.meta_path.insert(0, installed)
    if TYPE_CHECKING:
        from devtools.maintenance.admitted_proof.authority import (
            absolute,
            authenticate,
            authorize,
            unique,
        )
    else:
        from admitted_proof.authority import absolute, authenticate, authorize, unique

    raw = sys.stdin.buffer.read(65537)
    if len(raw) > 65536:
        raise ValueError("oversized request")
    request = json.loads(raw, object_pairs_hook=unique)
    driver = authorize(request, validate)
    root = absolute(request["root"])
    scratch = absolute(request["scratch"])
    cache = absolute(os.environ["NC_PROOF_CACHE"])
    executable = absolute(os.environ["NC_PROOF_ISABELLE"])
    for directory in (scratch, cache):
        info = directory.stat()
        if not directory.is_dir() or info.st_uid != os.getuid() or info.st_mode & 0o077:
            raise ValueError("expected private scratch and cache")
    if scratch == cache or scratch in cache.parents or cache in scratch.parents:
        raise ValueError("cache must outlive scratch")
    authenticate(root, request, driver, results=validate)
    os.chdir(root)
    os.environ.update(
        PATH=str(executable.parent) + os.pathsep + os.environ["PATH"],
        USER_HOME=str(cache / "home"),
    )
    # Only the operator's adapter and the authenticated NC and VT trees can
    # supply these modules. The request cannot specify a driver or command.
    installed.locations.update(
        devtools=str(root),
        number_compiler=str(root / "src"),
        verified_tooling=str(root),
    )
    if TYPE_CHECKING:
        from devtools.maintenance.admitted_proof.audit import verify_audit
        from devtools.maintenance.admitted_proof.execute import execute
        from devtools.maintenance.admitted_proof.kernel import verify_kernel
    else:
        from admitted_proof.audit import verify_audit
        from admitted_proof.execute import execute
        from admitted_proof.kernel import verify_kernel

    from devtools.checks.durable_receipts import require_durable_receipt_root
    from devtools.checks.proof_turn import Job

    require_durable_receipt_root(scratch, root)
    job = Job(root, request["source"], executable, cache, tuple(request["sessions"]))
    logs, lint = scratch / "turn", scratch / "lint"
    if not validate:
        if os.path.lexists(lint) or os.path.lexists(root / "results"):
            raise ValueError("expected fresh proof workspace")
        execute(job, logs, lint, deadline)
    if any(os.path.lexists(cache / name) for name in ("worktree", "active.json")):
        raise ValueError("cache still in use")
    kernel = verify_kernel(job, logs)
    reports, audit = verify_audit(job, request["base"], lint)
    result: dict[str, Any] = {key: request[key] for key in ("source", "tree", "pin")}
    result["sessions"] = [
        {
            "name": name,
            "kernel_sha256": kernel,
            "afp_sha256": reports[name][0],
            "theories": reports[name][1],
        }
        for name in job.roots
    ]
    result["dependency_audit_sha256"] = audit
    authenticate(root, request, driver, results=True)
    if validate and request["receipt"] != result:
        raise ValueError("receipt differs from independently reopened evidence")
    print(
        json.dumps(result, sort_keys=True, separators=(",", ":")), file=sys.__stdout__
    )


if __name__ == "__main__":
    with contextlib.redirect_stdout(sys.stderr):
        main()
