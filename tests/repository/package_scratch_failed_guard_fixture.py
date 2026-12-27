"""Leave an exposed scratch tree after a completed failed guarded child."""

import json
import os
import signal
import sys
from pathlib import Path
from unittest.mock import patch

from devtools.checks import package_scratch as module
from devtools.checks.validation_policy import POLICY_VERSION, PYTHON_COMMAND

store_name = sys.argv[1]
store = Path(store_name)
registry = store / "package-scratch"
run = store / "runs" / "failed-fixture"
run.mkdir(parents=True, mode=0o700)
registry.mkdir(mode=0o700)
with patch.object(module, "_registry", return_value=registry):
    lease = module.claim_package_scratch(store)
binding = lease.bind_guard(run, "native")
(lease.path / "generated").write_text("disposable", encoding="utf-8")
command = [
    sys.executable,
    "-m",
    "devtools.checks.package_release",
    "--all-native-extensions",
    "--output-dir",
    str(lease.path / "package-native"),
]
guard = {
    "name": "package-native",
    "command": command,
    "package_scratch": binding,
    "outcome": "child_failed",
    "process_outcome": "child_failed",
    "child_returncode": 2,
    "cleanup_confirmed": True,
    "evidence_mode": "acceptance",
    "policy_version": POLICY_VERSION,
    "timeout_seconds": PYTHON_COMMAND.timeout_seconds,
    "memory_bytes": PYTHON_COMMAND.memory_bytes,
    "proof_generation": "a" * 32,
    "git_source_before": {"git_commit": "fixture", "git_dirty": False},
    "git_source_after": {"git_commit": "fixture", "git_dirty": False},
    "git_state_stable_for_mode": True,
    "git_revision_stable": True,
}
manifest = {
    "outcome": "interrupted",
    "cacheable": False,
    "reusable": False,
    "acceptance_verified": False,
    "durable_receipts": True,
    "evidence_mode": "acceptance",
    "git_source_before": {"git_commit": "fixture", "git_dirty": False},
    "steps": [guard],
}
(run / "package-native.json").write_text(json.dumps(guard), encoding="utf-8")
(run / "manifest.json").write_text(json.dumps(manifest), encoding="utf-8")
(run / "designated.whl").write_bytes(b"keep")
print(lease.path, flush=True)
if sys.argv[2:] == ["sigkill"]:
    os.kill(os.getpid(), signal.SIGKILL)
sys.exit(42)
