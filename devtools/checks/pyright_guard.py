"""Execute shared bundled Pyright batches with the shared sanitized environment."""

from __future__ import annotations

import argparse
import hashlib
import importlib.metadata
import json
import os
from pathlib import Path

from devtools.checks.pyright_policy import node_digest, pyright_entrypoint
from verified_tooling.quality import pyright_runtime

# Aggregate of the ordered path and content SHA-256 values from the official
# pyright-1.1.414-py3-none-any wheel; no runtime download or npm is used.
BUNDLED_SHA256 = "4545b4125ded548d04054489b31915916690f41d3dbedbc8566ad5307416da74"


def _digest_file(path: Path) -> bytes:
    if path.is_symlink() or not path.is_file():
        raise ValueError("runtime input is not a regular file")
    before = path.stat()
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    after = path.stat()
    if (
        before.st_dev,
        before.st_ino,
        before.st_size,
        before.st_mtime_ns,
        before.st_ctime_ns,
    ) != (
        after.st_dev,
        after.st_ino,
        after.st_size,
        after.st_mtime_ns,
        after.st_ctime_ns,
    ):
        raise ValueError("runtime input changed while hashing")
    return digest.digest()


def bundled_digest(package: Path) -> str:
    digest = hashlib.sha256()
    for path in sorted(
        package.rglob("*"), key=lambda item: item.relative_to(package).as_posix()
    ):
        if path.is_symlink():
            raise ValueError("symlink in bundled Pyright")
        if path.is_file():
            digest.update(
                ("pyright/dist/" + path.relative_to(package).as_posix()).encode()
                + b"\0"
            )
            digest.update(_digest_file(path))
    return digest.hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--worker", action="store_true")
    parser.add_argument("--node", type=Path, required=True)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--node-sha256")
    parser.add_argument("--config", type=Path)
    parser.add_argument("files", nargs="*")
    options = parser.parse_args()
    for key in (
        "PYRIGHT_PYTHON_FORCE_VERSION",
        "PYRIGHT_PYTHON_PYLANCE_VERSION",
        "PYRIGHT_PYTHON_NODE_VERSION",
    ):
        if key in os.environ:
            raise ValueError(f"unsupported Pyright version override: {key}")
    root = Path.cwd().resolve(strict=True)
    runtime = pyright_runtime.resolve()
    if importlib.metadata.version("nodeenv") != "1.12.0":
        raise ValueError("nodeenv does not match the pinned version")
    if pyright_entrypoint(root) != runtime.script:
        raise ValueError("Pyright entrypoint changed during preflight")
    if runtime.node != options.node.resolve(strict=True):
        raise ValueError("configured Node differs from the shared runtime")
    node_sha256 = node_digest(runtime.node)
    if options.verify:
        if options.node_sha256 is not None:
            parser.error("verification must observe Node independently")
    elif options.node_sha256 != node_sha256:
        raise ValueError("Node bytes differ from the admitted runtime")
    bundle = bundled_digest(runtime.script.parent)
    if bundle != BUNDLED_SHA256:
        raise ValueError("bundled Pyright differs from the verified wheel")
    if options.verify:
        if options.files:
            parser.error("verification accepts no source files")
        print(
            json.dumps(
                {
                    "pyright": pyright_runtime.PYRIGHT,
                    "bundle_sha256": bundle,
                    "node": pyright_runtime.NODE,
                    "node_sha256": node_sha256,
                }
            )
        )
        return 0
    if not options.files or len(options.files) > pyright_runtime.MAX_FILES:
        parser.error("a source batch must contain 1..200 files")
    resolved = tuple((root / value).resolve(strict=True) for value in options.files)
    if len(set(resolved)) != len(resolved) or any(
        not path.is_relative_to(root)
        or not path.is_file()
        or path.suffix not in {".py", ".pyi"}
        or any(part.startswith(".") for part in path.relative_to(root).parts)
        for path in resolved
    ):
        raise ValueError("invalid, hidden, duplicate or foreign Pyright source")
    paths = [str(path) for path in resolved]
    if options.config is None:
        raise ValueError("a parent-owned shared Pyright config is required")
    from verified_tooling.quality import presets

    with presets.configured(root) as expected:
        if options.config.read_bytes() != expected[2].read_bytes():
            raise ValueError("Pyright config differs from the shared preset")
    batches = tuple(pyright_runtime.batches(runtime, options.config, paths))
    if len(batches) != 1:
        raise ValueError("guarded Pyright command requires one shared batch")
    batch = batches[0]
    os.execve(batch.argv[0], batch.argv, batch.environment())
    raise AssertionError("execve returned")


if __name__ == "__main__":
    from devtools.runs import run_reported

    raise SystemExit(run_reported(main))
