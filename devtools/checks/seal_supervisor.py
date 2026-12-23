"""Supervise an exec-only coverage verifier while the release owner stays live."""

from __future__ import annotations

import json
import os
import shutil
import signal
import sys
import tempfile
import time
from collections.abc import Callable
from pathlib import Path
from typing import Any

from devtools.checks.bounded_release_evidence import publish_verified_coverage
from devtools.checks.durable_receipts import read_validated_scratch
from devtools.checks.process_guard import run_guarded
from devtools.checks.pytest_shard_origin import OriginContext
from devtools.checks.seal_verification import context_payload
from devtools.checks.validation_policy import PYTHON_MEMORY_BYTES
from devtools.git_source import PreserveAcceptanceCheckoutError
from number_compiler.arithmetic.contracts.input_validation import string_keyed_mapping


def supervised_seal(
    context: OriginContext,
    *,
    timeout: float = 1200,
    on_retry: Callable[[int], None] | None = None,
) -> dict[str, Any]:
    """Verify in a guarded child, then publish only from the live owner."""
    if not context.durable or context.durable_run is None or context.durable_run.closed:
        raise ValueError("a live durable owner is required")
    if not 0 < timeout <= 1200:
        raise ValueError("invalid seal timeout")
    deadline = time.monotonic() + timeout
    for attempt in range(2):
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            raise TimeoutError("seal deadline expired")
        scratch = Path(tempfile.mkdtemp(prefix="number-compiler-seal-attempt-"))
        retired = False
        try:
            source = scratch / "input.json"
            source.write_text(json.dumps(context_payload(context), sort_keys=True))
            source.chmod(0o600)
            xml = scratch / "coverage.xml"
            result = scratch / "verification.json"
            command = (
                sys.executable,
                "-B",
                "-m",
                "devtools.checks.release",
                "seal-verify",
                str(source),
                str(xml),
                str(result),
            )
            guard = run_guarded(
                command,
                cwd=context.repository,
                output=scratch / "guard.log",
                timeout=remaining,
                memory_bytes=PYTHON_MEMORY_BYTES,
                environment={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"},
            )
            if not guard.cleanup_confirmed:
                raise PreserveAcceptanceCheckoutError(
                    "seal verifier retirement unconfirmed"
                )
            retired = True
            if guard.outcome != "completed" or guard.child_returncode != 0:
                if (
                    guard.outcome == "child_failed"
                    and attempt == 0
                    and guard.child_returncode
                    in (
                        -signal.SIGKILL,
                        -signal.SIGTERM,
                    )
                ):
                    if on_retry is not None:
                        on_retry(guard.child_returncode)
                    continue
                raise RuntimeError(
                    f"seal verifier failed: {guard.outcome} ({guard.child_returncode})"
                )
            payload, _ = read_validated_scratch(result, 2 * 1024**2)
            value = string_keyed_mapping(json.loads(payload))
            if value is None:
                raise ValueError("invalid seal verification report")
            data, _ = read_validated_scratch(xml, 256 * 1024**2)
            return publish_verified_coverage(context, dict(value), data)

        finally:
            if retired:
                shutil.rmtree(scratch)
    raise AssertionError("unreachable")
