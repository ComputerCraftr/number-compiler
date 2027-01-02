"""Hosted paired wheels for the portable C++ periodic tile and Python fallback."""

from __future__ import annotations

import hashlib
import json
import os
import platform
import re
import subprocess
import sys
import tempfile
import tomllib
import traceback
import zipfile
from pathlib import Path
from uuid import uuid4

from verified_tooling.ci_plan import guest, guest_transport
from verified_tooling.ci_plan.platform_matrix import Platform, matrix
from verified_tooling.git_support.checkout import git_bytes
from verified_tooling.host_lease.platforms import current_host
from verified_tooling.process import python_process as process
from verified_tooling.process.reporting import error, failure_context

LINKS = frozenset({"verified_tooling"})
MARKER = "nc-wheel-source"
TILE = "_power_quotient_tile"
ROWS = matrix(
    (
        Platform("linux", "host", "3.14", "gcc", "wheel"),
        Platform("macos", "host", "3.14", "clang", "wheel"),
        Platform("windows", "host", "3.14", "msvc", "wheel"),
        Platform("freebsd", "15.1", "3.12", "clang", "wheel"),
    )
)


def check_host(system: str) -> None:
    (row,) = (item for item in ROWS if item["os"] == system)
    host = current_host()
    if (
        host.os != system
        or host.arch != row["arch"]
        or sys.implementation.name != "cpython"
        or f"{sys.version_info.major}.{sys.version_info.minor}" != row["python"]
        or (
            system == "freebsd"
            and not platform.release().startswith(row["release"] + "-RELEASE")
        )
    ):
        raise ValueError(f"unexpected wheel host: {host}, {sys.version}")


def transfer(root: Path, revision: str) -> None:
    identity = guest.source_identity(root, revision, LINKS)
    remote = "/tmp/nc-wheel-" + uuid4().hex
    source = remote + "/source"
    transport = guest_transport.Transport(
        "freebsd", remote, source, source + "/devtools/maintenance/platform_wheels.py"
    )

    created = False

    def send(command: list[str]) -> None:
        nonlocal created
        process.run(command, check=True, timeout=180)
        if command[:3] == ["ssh", transport.peer, "mkdir"]:
            created = True

    try:
        guest_transport.stage(
            root,
            identity,
            transport,
            pin_marker=MARKER,
            markers={},
            validate_inputs=lambda path: guest.authenticate_checkout(path, identity),
            run=send,
        )
        process.run(
            [
                "ssh",
                transport.peer,
                f"cd {source} && PYTHONPATH=src /usr/local/bin/python3.12 -B -m devtools.maintenance.platform_wheels freebsd",
            ],
            check=True,
            timeout=600,
        )
    finally:
        if created:
            send(["ssh", transport.peer, "rm", "-rf", remote])


def interpreter(directory: Path) -> str:
    return str(directory / ("Scripts/python.exe" if os.name == "nt" else "bin/python"))


def build_tools(root: Path, work: Path) -> str:
    metadata = tomllib.loads((root / "pyproject.toml").read_text("utf-8"))
    (backend,) = metadata["build-system"]["requires"]
    (installer,) = (
        x
        for x in metadata["project"]["optional-dependencies"]["dev"]
        if x.startswith("pip==")
    )
    if not backend.startswith("setuptools=="):
        raise ValueError("expected pinned setuptools backend")
    tools = work / "tools"
    process.run(
        process.python_argv("source", "-m", "venv", "--without-pip", str(tools)),
        check=True,
        timeout=60,
    )
    python = interpreter(tools)
    process.run(
        process.pip_install_argv(
            "--only-binary=:all:", "--no-deps", installer, backend, target_python=python
        ),
        check=True,
        timeout=120,
    )
    actual = process.check_output(
        process.python_argv(
            "isolated",
            "-c",
            "from importlib.metadata import version; print(*(p+'=='+version(p) for p in ('pip','setuptools')))",
            executable=python,
        ),
        text=True,
        timeout=30,
    ).split()
    if actual != [installer, backend]:
        raise ValueError("wheel build tool mismatch")
    print(sys.version, actual, flush=True)
    return python


def check_mode(root: Path, work: Path, python: str, mode: str) -> None:
    from devtools.checks.installed_distribution import validate_wheel_contents
    from devtools.linux_release_guest import check_no_bytecode
    from number_compiler.kernels._native_build import EXTENSION_FLAGS
    from tests.sequences.power_numbers.support.predecessor import literal_predecessor

    if mode not in {"pure", "native"}:
        raise ValueError("unknown wheel mode")
    native = mode == "native"
    source = work / mode
    archive = work / "package.zip"
    if not archive.exists():
        git_bytes(
            root,
            "archive",
            "--format=zip",
            "-o",
            str(archive),
            "HEAD",
            "src",
            "setup.py",
            "MANIFEST.in",
            "pyproject.toml",
            "LICENSE",
            "README.md",
        )
    with zipfile.ZipFile(archive) as files:
        files.extractall(source)
    env = dict(os.environ)
    env.pop("PYTHONPATH", None)
    env.update(dict.fromkeys(EXTENSION_FLAGS.values(), "0"))
    env[EXTENSION_FLAGS[TILE]] = str(int(native))
    env["NUMBER_COMPILER_ENABLE_NATIVE_POWER_QUOTIENT"] = "1"
    wheels = work / (mode + "-wheel")
    build = process.run(
        process.python_argv(
            "isolated",
            "-m",
            "pip",
            "wheel",
            "--verbose",
            "--no-index",
            "--no-build-isolation",
            "--no-deps",
            "--no-cache-dir",
            "--wheel-dir",
            str(wheels),
            ".",
            executable=python,
        ),
        cwd=source,
        env=env,
        timeout=120,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        errors="replace",
    )
    if build.returncode:
        diagnostic = failure_context(
            build.stdout, (re.compile(r"error (?:C|LNK|D)[0-9]+|fatal error:|error:"),)
        )
        error(f"{mode} build", diagnostic.headline or build.stdout[-1600:])
        build.check_returncode()
    (wheel,) = wheels.glob("*.whl")
    validate_wheel_contents(wheel, source / "src", extensions=(TILE,) if native else ())
    target = work / (mode + "-installed")
    process.run(
        process.python_argv(
            "isolated", "-m", "venv", "--without-pip", str(target), executable=python
        ),
        env=env,
        cwd=work,
        check=True,
        timeout=60,
    )
    check_no_bytecode(target)
    installed = interpreter(target)
    process.run(
        process.pip_install_argv(
            "--no-index",
            "--no-deps",
            str(wheel),
            executable=python,
            target_python=installed,
        ),
        cwd=work,
        env=env,
        check=True,
        timeout=60,
    )
    check_no_bytecode(target)
    word = literal_predecessor(5, 4, 5)
    fixture = root / "tests/validation/runtime/predecessor_wordram_fixture.py"
    output = process.check_output(
        process.python_argv(
            "isolated",
            str(fixture),
            mode,
            str(word % 65537),
            str(word % 65535),
            executable=installed,
        ),
        cwd=work,
        env=env,
        timeout=30,
        text=True,
    )
    if output.strip() != f"passed {mode} periodic tile":
        raise ValueError("missing installed wheel checks")
    check_no_bytecode(target)
    print(
        output.strip(),
        wheel.name,
        hashlib.sha256(wheel.read_bytes()).hexdigest(),
        flush=True,
    )


def main(system: str) -> None:
    root = Path.cwd().resolve()
    if system == "transfer":
        transfer(root, os.environ["GITHUB_SHA"])
        return
    check_host(system)
    identity = (
        guest_transport.verify_staged_source(root, MARKER, LINKS)
        if system == "freebsd"
        else guest.source_identity(root, os.environ["GITHUB_SHA"], LINKS)
    )
    print(
        json.dumps(
            [
                identity.revision,
                identity.tree,
                identity.links,
                system,
                platform.release(),
            ]
        ),
        flush=True,
    )
    with tempfile.TemporaryDirectory(prefix="nc-pair-") as directory:
        work = Path(directory).resolve()
        python = build_tools(root, work)
        for mode in ("pure", "native"):
            check_mode(root, work, python, mode)
    guest.authenticate_checkout(root, identity)


if __name__ == "__main__":
    try:
        main(sys.argv[1])
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError):
        error("Installed wheel check", traceback.format_exc()[-1800:])
        raise
