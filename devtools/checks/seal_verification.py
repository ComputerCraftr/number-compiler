"""Read-only exec worker for bounded coverage verification.

The parent alone owns durable publication and release-lane authority.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
from typing import Any, cast

from devtools.checks.bounded_release_evidence import verify_bounded_coverage
from devtools.checks.pytest_shard_origin import OriginContext


class _ReadOnlyOwner:
    def __init__(self, root: Path) -> None:
        self.path = root

    def ensure_durable_directory(self, relative: str) -> None:
        if relative != "bounded/shard-origins":
            raise ValueError("unexpected origin directory")
        path = self.path / relative
        if path.is_symlink() or not path.is_dir():
            raise ValueError("missing origin directory")


def context_payload(context: OriginContext) -> dict[str, object]:
    return {
        "repository": str(context.repository),
        "run_root": str(context.run_root),
        "source": dict(context.source),
        "policy": dict(context.policy),
        "wheels": context.wheels,
        "runtime_roots": [(n, str(p), d) for n, p, d in context.runtime_roots],
        "tool_versions": context.tool_versions,
        "base_environment_digest": context.base_environment_digest,
    }


def verify(payload: dict[str, Any], output: Path) -> dict[str, object]:
    repository = Path(payload["repository"])
    run_root = Path(payload["run_root"])
    owner = _ReadOnlyOwner(run_root.parent)
    context = OriginContext(
        repository,
        run_root,
        payload["source"],
        payload["policy"],
        tuple(payload["wheels"]),
        tuple((n, Path(p), d) for n, p, d in payload["runtime_roots"]),
        tuple(tuple(item) for item in payload["tool_versions"]),
        payload["base_environment_digest"],
        True,
        cast(Any, owner),
    )
    return verify_bounded_coverage(context, output)


def main(arguments: list[str]) -> int:
    if len(arguments) != 3:
        raise ValueError("expected input, XML output and JSON result paths")
    source, output, result = map(Path, arguments)
    if source.is_symlink() or source.stat().st_size > 1024 * 1024:
        raise ValueError("unsafe verification input")
    payload = json.loads(source.read_bytes())
    value = verify(payload, output)
    with result.open("xb") as stream:
        stream.write(json.dumps(value, sort_keys=True).encode())
        stream.flush()
        os.fsync(stream.fileno())
    return 0
