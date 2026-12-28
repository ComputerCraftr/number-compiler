"""Run the source-pinned NC hosted checks locally or in hosted CI."""

from __future__ import annotations

import argparse
import hashlib
import importlib.metadata
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Protocol

from verified_tooling.ci_plan.plan import Identity, Step, execute

from devtools.checks.host_platform import host_platform
from devtools.checks.process_guard import run_guarded
from devtools.checks.validation_policy import PYTHON_COMMAND, PYTHON_MEMORY_BYTES


def _git(root: Path, *args: str) -> bytes:
    env = {**os.environ, "GIT_NO_REPLACE_OBJECTS": "1"}
    return subprocess.check_output(("git", *args), cwd=root, env=env, timeout=30)


def checkout_identity(root: Path, tip: str) -> tuple[str, str]:
    head = _git(root, "rev-parse", "HEAD").strip().decode("ascii")
    if head != tip:
        raise ValueError("checkout HEAD does not match the requested tip")
    expected = _git(root, "rev-parse", "HEAD:verified_tooling").strip().decode("ascii")
    actual = (
        _git(root / "verified_tooling", "rev-parse", "HEAD").strip().decode("ascii")
    )
    if actual != expected or _git(root / "verified_tooling", "status", "--porcelain"):
        raise ValueError("shared tooling checkout does not match its clean gitlink")
    if _git(root, "status", "--porcelain", "--untracked-files=no"):
        raise ValueError("tracked checkout is not clean")
    return _git(root, "rev-parse", "HEAD^{tree}").strip().decode("ascii"), actual


def _guard(
    command: tuple[str, ...], root: Path, temp: Path, name: str, timeout: float
) -> int:
    result = run_guarded(
        command,
        output=temp / (name + ".log"),
        cwd=root,
        timeout=timeout,
        memory_bytes=PYTHON_MEMORY_BYTES,
        environment={
            **os.environ,
            "GIT_NO_REPLACE_OBJECTS": "1",
            "PYTHONDONTWRITEBYTECODE": "1",
            "PYTHONPATH": "src",
        },
    )
    log = temp / (name + ".log")
    if log.exists():
        sys.stdout.buffer.write(log.read_bytes())
        sys.stdout.buffer.flush()
    return 0 if result.outcome == "completed" and result.cleanup_confirmed else 1


def _revision(value: str) -> None:
    if not re.fullmatch(r"(?:[0-9a-f]{40}|[0-9a-f]{64})", value) or not value.strip(
        "0"
    ):
        raise ValueError("expected an exact nonzero Git revision")


def preflight(root: Path, base: str, tip: str, temp: Path) -> None:
    _revision(base)
    _revision(tip)
    checkout_identity(root, tip)
    command = (
        sys.executable,
        "-B",
        "-m",
        "devtools.maintenance.commit_policy",
        "check",
        base,
        tip,
    )
    if _guard(command, root, temp, "commit-policy", PYTHON_COMMAND.timeout_seconds):
        raise ValueError("commit policy rejected the proposed range")
    checkout_identity(root, tip)


def _changed(
    root: Path, base: str, tip: str, *paths: str, added: bool = False
) -> tuple[str, ...]:
    _revision(base)
    _revision(tip)
    args = ["diff", "--name-only", "-z", "--no-renames"]
    if added:
        args.append("--diff-filter=AM")
    raw = _git(root, *args, base, tip, "--", *paths)
    if not raw:
        return ()
    if not raw.endswith(b"\0"):
        raise ValueError("invalid Git pathname inventory")
    return tuple(os.fsdecode(path) for path in raw[:-1].split(b"\0"))


class _Digest(Protocol):
    def update(self, data: bytes, /) -> None: ...


def _digest_file(digest: _Digest, path: Path, label: str) -> None:
    before = path.stat()
    digest.update(label.encode())
    digest.update(b"\0")
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    after = path.stat()
    if (before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns) != (
        after.st_dev,
        after.st_ino,
        after.st_size,
        after.st_mtime_ns,
    ):
        raise ValueError(f"tool file changed: {path}")


def _digest_distribution(name: str) -> str:
    dist = importlib.metadata.distribution(name)
    if dist.files is None:
        raise ValueError(f"missing installed file inventory for {name}")
    digest = hashlib.sha256()
    for relative in sorted(dist.files, key=str):
        path = Path(str(dist.locate_file(relative)))
        if not path.is_file():
            raise ValueError(f"missing installed distribution file: {name}")
        _digest_file(digest, path, str(relative))
    return f"{dist.version}:{digest.hexdigest()}"


def _digest_tree(root: Path) -> str:
    digest = hashlib.sha256()
    for path in sorted(root.rglob("*")):
        if path.is_symlink():
            raise ValueError("unexpected symlink in Pyright package")
        if path.is_file():
            _digest_file(digest, path, str(path.relative_to(root)))
    return digest.hexdigest()


def _executable_identity(path: Path) -> str:
    resolved = path.resolve(strict=True)
    digest = hashlib.sha256()
    _digest_file(digest, resolved, str(resolved))
    return f"{resolved}:{digest.hexdigest()}"


def observe(root: Path, tip: str, features: tuple[str, ...]) -> Identity:
    tree, link = checkout_identity(root, tip)
    pyright = root / "devtools/typing/node_modules/.bin/pyright"
    node = shutil.which("node")
    if node is None:
        raise ValueError("node is required")
    versions = tuple(
        (name, _digest_distribution(name)) for name in ("mypy", "pytest", "ruff")
    )
    node_version = (
        subprocess.check_output((node, "--version"), timeout=10).decode().strip()
    )
    pyright_version = (
        subprocess.check_output((str(pyright), "--version"), timeout=10)
        .decode()
        .strip()
    )
    pyright_digest = _digest_tree(root / "devtools/typing/node_modules/pyright")
    environment = {
        **os.environ,
        "GIT_NO_REPLACE_OBJECTS": "1",
        "PYTHONDONTWRITEBYTECODE": "1",
        "PYTHONPATH": "src",
    }
    environment_digest = hashlib.sha256(
        json.dumps(environment, sort_keys=True).encode()
    ).hexdigest()
    host = host_platform()
    return Identity(
        revision=tip,
        tree=tree,
        links=(("verified_tooling", link),),
        platform=host.system,
        os_version=platform.release(),
        arch=host.machine,
        target=sys.implementation.cache_tag or "unknown",
        tools=(
            ("python", f"{sys.version}:{_executable_identity(Path(sys.executable))}"),
            *versions,
            ("node", f"{node_version}:{_executable_identity(Path(node))}"),
            ("pyright", f"{pyright_version}:{pyright_digest}"),
        ),
        profile="nc-scoped-source",
        features=features,
        artifact="none",
        cap=PYTHON_MEMORY_BYTES,
        cwd=str(root),
        environment_digest=environment_digest,
    )


def plan(
    root: Path, base: str, tip: str, temp: Path, identity: Identity
) -> tuple[Step, ...]:
    python = (sys.executable, "-B")
    files = tuple(
        "./" + path for path in _changed(root, base, tip, "*.py", "*.pyi", added=True)
    )
    docs = bool(_changed(root, base, tip, "docs", "README.md"))
    api = bool(_changed(root, base, tip, "src", "tests/api"))
    tooling = bool(
        _changed(
            root,
            base,
            tip,
            "devtools",
            "tests/repository",
            "verified_tooling",
            ".github",
        )
    )
    proofs = bool(_changed(root, base, tip, "proofs/isabelle"))
    commands: list[tuple[str, tuple[str, ...]]] = [
        (
            "toolchain",
            (
                *python,
                "-c",
                'from pathlib import Path; from devtools.checks.toolchain_policy import quality_toolchain_violations; errors = quality_toolchain_violations(Path.cwd()); raise SystemExit("\\n".join(errors) if errors else 0)',
            ),
        )
    ]
    if files:
        commands.extend(
            [
                ("format", (*python, "-m", "ruff", "format", "--check", "--", *files)),
                ("lint", (*python, "-m", "ruff", "check", "--", *files)),
                ("mypy", (*python, "-m", "mypy", "--strict", "--", *files)),
                (
                    "pyright",
                    (
                        "devtools/typing/node_modules/.bin/pyright",
                        "--project",
                        "pyproject.toml",
                        *files,
                    ),
                ),
            ]
        )
    selectors = ["--select", "tests/repository/test_strong_components.py"]
    if docs:
        commands.append(("docs", (*python, "-m", "devtools.checks.docs_index")))
        selectors.extend(("--select", "tests/repository/test_docs_index.py"))
    if api:
        selectors.extend(("--select", "tests/api/test_marked_tick_admission.py"))
    if tooling:
        selectors.extend(
            (
                "--select",
                "tests/repository/test_quality_failfast.py",
                "--select",
                "tests/repository/test_isabelle_format_snapshot.py",
                "--select",
                "tests/repository/test_scoped_ci.py",
            )
        )
    if proofs:
        commands.append(
            (
                "proof-index",
                (
                    *python,
                    "-m",
                    "devtools.checks.isabelle_proof_index",
                    "--release-summary-json",
                    str(temp / "proofs.json"),
                ),
            )
        )
        selectors.extend(("--select", "tests/repository/test_isabelle_proof_index.py"))
    commands.append(
        (
            "unit",
            (
                *python,
                "-m",
                "devtools.checks.release",
                "--suite",
                "unit",
                "--output-dir",
                str(temp / "nc-unit"),
                *selectors,
            ),
        )
    )
    steps: list[Step] = []
    for name, argv in commands:
        steps.append(Step(name, identity, argv, (steps[-1].name,) if steps else ()))
    return tuple(steps)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("preflight", "run"))
    parser.add_argument("base")
    parser.add_argument("tip")
    parser.add_argument(
        "--temp",
        type=Path,
        default=Path(os.environ.get("RUNNER_TEMP", tempfile.gettempdir())),
    )
    options = parser.parse_args()
    root = Path.cwd().resolve(strict=True)
    temp = options.temp.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="nc-scoped-ci-", dir=temp) as directory:
        logs = Path(directory)
        preflight(root, options.base, options.tip, logs)
        if options.phase == "preflight":
            return 0
        identity = observe(
            root, options.tip, tuple(sorted(_changed(root, options.base, options.tip)))
        )
        steps = plan(root, options.base, options.tip, temp, identity)

        def run(step: Step) -> int:
            checkout_identity(root, options.tip)
            timeout = 840 if step.name == "unit" else PYTHON_COMMAND.timeout_seconds
            return _guard(step.argv, root, logs, step.name, timeout)

        outcomes = execute(steps, run)
        checkout_identity(root, options.tip)
        return (
            0
            if all(outcome.status in {"passed", "reused"} for outcome in outcomes)
            else 1
        )


if __name__ == "__main__":
    raise SystemExit(main())
