"""Child-process registration protocol for the Darwin Isabelle watchdog.

This worker is launched by an existing guard, which admits every connection
before the official helper or an Isabelle script can run.
"""

from __future__ import annotations

import os
import signal
import socket
import subprocess
import sys
import time
from pathlib import Path

SOCKET_ENV = "NC_DARWIN_ISABELLE_SOCKET"
TOKEN_ENV = "NC_DARWIN_ISABELLE_TOKEN"
WRAPPER_ENV = "NC_DARWIN_ISABELLE_WRAPPER"
BOOTSTRAP_ENV = "NC_DARWIN_ISABELLE_BOOTSTRAP"
_ORIGINAL = "NC_DARWIN_ISABELLE_ORIGINAL"


def connect(role: bytes) -> socket.socket:
    client = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    remaining = (
        float(os.environ["NUMBER_COMPILER_DEADLINE_MONOTONIC"]) - time.monotonic()
    )
    if remaining <= 0:
        raise TimeoutError("Isabelle registration deadline expired")
    client.settimeout(remaining)
    client.connect(os.environ[SOCKET_ENV])
    client.sendall(role + os.environ[TOKEN_ENV].encode("ascii") + b"\n")
    if client.recv(1) != b"1":
        raise RuntimeError("Isabelle worker registration refused")
    return client


def setup(arguments: list[str]) -> None:
    original = os.environ["ISABELLE_BASH_PROCESS"]
    path = Path(original).resolve()
    home = Path(os.environ["ISABELLE_HOME"]).resolve()
    if (
        not path.is_file()
        or path.name != "bash_process"
        or not path.is_relative_to((home / "contrib").resolve())
    ):
        raise ValueError("Isabelle Bash.Process is not the local bundled component")
    os.environ[_ORIGINAL] = original
    os.environ["NC_DARWIN_ISABELLE_OLD_BASH_ENV"] = os.environ.get("BASH_ENV", "")
    os.environ["ISABELLE_BASH_PROCESS"] = os.environ[WRAPPER_ENV]
    with connect(b"S"):
        pass
    spawn_anchor("R")
    os.execvpe(arguments[0], arguments, os.environ)


def launcher(arguments: list[str]) -> None:
    with connect(b"L") as channel:
        env = dict(os.environ)
        env["BASH_ENV"] = env[BOOTSTRAP_ENV]
        process = subprocess.Popen(
            (env[_ORIGINAL], *arguments),
            env=env,
            stdin=None,
            stdout=subprocess.PIPE,
            bufsize=0,
        )
        assert process.stdout is not None
        first = process.stdout.readline(64)
        if not first or not first.endswith(b"\n"):
            raise RuntimeError("official Isabelle helper did not issue its group")
        receipt = b""
        while not receipt.endswith(b"\n") and len(receipt) < 64:
            part = channel.recv(64 - len(receipt))
            if not part:
                break
            receipt += part
        if receipt != b"G" + first:
            raise RuntimeError("Isabelle helper group lacks an authenticated anchor")
        os.write(sys.stdout.fileno(), first)
        while chunk := os.read(process.stdout.fileno(), 65536):
            view = memoryview(chunk)
            while view:
                view = view[os.write(sys.stdout.fileno(), view) :]
        code = process.wait()
        raise SystemExit(code if code >= 0 else 128 - code)


def bootstrap() -> None:
    shell = os.getppid()
    if os.getsid(shell) != shell or os.getpgid(shell) != shell:
        return
    spawn_anchor("A")


def spawn_anchor(role: str) -> None:
    read_fd, write_fd = os.pipe()
    try:
        subprocess.Popen(
            (sys.executable, "-I", "-B", __file__, "anchor", str(write_fd), role),
            pass_fds=(write_fd,),
            stdin=subprocess.DEVNULL,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )
    finally:
        os.close(write_fd)
    try:
        if os.read(read_fd, 1) != b"1":
            raise RuntimeError("Isabelle group anchor was not admitted")
    finally:
        os.close(read_fd)


def anchor(descriptor: int, role: str) -> None:
    signal.signal(signal.SIGTERM, signal.SIG_IGN)
    signal.signal(signal.SIGINT, signal.SIG_IGN)
    signal.signal(signal.SIGQUIT, signal.SIG_IGN)
    with connect(role.encode("ascii")) as channel:
        channel.settimeout(None)
        os.write(descriptor, b"1")
        os.close(descriptor)
        while True:
            command = channel.recv(1)
            if not command or command == b"C":
                return
            if command == b"T":
                os.killpg(os.getpgrp(), signal.SIGTERM)
                channel.sendall(b"1")
            elif command == b"K":
                os.killpg(os.getpgrp(), signal.SIGKILL)
                raise AssertionError("SIGKILL returned")
            else:
                raise RuntimeError("invalid Isabelle anchor request")


def main() -> None:
    role, *arguments = sys.argv[1:]
    if role == "setup":
        setup(arguments)
    elif role == "launch":
        launcher(arguments)
    elif role == "bootstrap":
        bootstrap()
    elif role == "anchor":
        anchor(int(arguments[0]), arguments[1])
    else:
        raise ValueError("unsupported Darwin Isabelle worker role")


if __name__ == "__main__":
    main()
