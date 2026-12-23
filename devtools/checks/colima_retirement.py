"""Fence one Docker guest before a bounded validation turn releases its lease."""

from __future__ import annotations

import json
import re
import subprocess
import tempfile
import uuid
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path

from devtools.checks.guard_output import GuardResult
from devtools.checks.proof_turn import run_short_turn

_LABEL = "org.numbercompiler.validation-turn"
_ID = re.compile(r"[0-9a-f]{64}\Z")


def _docker(*args: str) -> str:
    result = subprocess.run(
        ("docker", *args), check=True, capture_output=True, text=True, timeout=15
    )
    return result.stdout.strip()


def _daemon(context: str) -> tuple[str, str]:
    if _docker("context", "show") != context:
        raise RuntimeError("Docker context changed")
    endpoint = json.loads(
        _docker(
            "context", "inspect", "--format", "{{json .Endpoints.docker.Host}}", context
        )
    )
    identity = _docker("--context", context, "info", "--format", "{{.ID}}")
    if not isinstance(endpoint, str) or not endpoint or not identity:
        raise RuntimeError("Docker context or daemon identity unavailable")
    return endpoint, identity


@dataclass(frozen=True)
class ColimaFence:
    """Own exactly one named container on a pinned Docker context and daemon."""

    context: str
    endpoint: str
    daemon_id: str
    nonce: str
    directory: Path
    directory_identity: tuple[int, int]

    @classmethod
    def prepare(cls, context: str, scratch: Path) -> ColimaFence:
        if not context or not scratch.is_absolute() or not scratch.is_dir():
            raise ValueError("require a Docker context and absolute scratch directory")
        endpoint, daemon_id = _daemon(context)
        directory = Path(
            tempfile.mkdtemp(prefix="number-compiler-colima-", dir=scratch)
        )
        info = directory.stat()
        return cls(
            context,
            endpoint,
            daemon_id,
            uuid.uuid4().hex,
            directory,
            (info.st_dev, info.st_ino),
        )

    @property
    def name(self) -> str:
        return "number-compiler-turn-" + self.nonce

    @property
    def cidfile(self) -> Path:
        return self.directory / "container.cid"

    def check_ready(self) -> None:
        """Recheck the pinned daemon while holding the validation lease."""
        info = self.directory.stat()
        if (
            self.directory.is_symlink()
            or (info.st_dev, info.st_ino) != self.directory_identity
            or self.cidfile.exists()
            or self.cidfile.is_symlink()
            or _daemon(self.context) != (self.endpoint, self.daemon_id)
        ):
            raise RuntimeError("container fence or pinned Docker daemon changed")

    def argv(
        self,
        image: str,
        command: tuple[str, ...],
        *,
        mounts: tuple[tuple[Path, str, bool], ...] = (),
    ) -> tuple[str, ...]:
        """Build a reviewed offline container invocation with fixed ownership."""
        if (
            not image
            or image.startswith("-")
            or not command
            or self.cidfile.exists()
            or self.cidfile.is_symlink()
        ):
            raise ValueError("invalid image, command, or reused container fence")
        args: list[str] = [
            "docker",
            "--context",
            self.context,
            "run",
            "--init",
            "--network",
            "none",
            "--name",
            self.name,
            "--label",
            f"{_LABEL}={self.nonce}",
            "--cidfile",
            str(self.cidfile),
        ]
        for host, guest, read_only in mounts:
            if (
                not host.is_absolute()
                or not guest.startswith("/")
                or ":" in str(host)
                or ":" in guest
            ):
                raise ValueError("invalid container bind mount")
            args.extend(("--volume", f"{host}:{guest}" + (":ro" if read_only else "")))
        return (*args, image, *command)

    def retired(self) -> bool:
        """Remove only the owned container; false quarantines uncertain turns."""
        try:
            info = self.directory.stat()
            if (
                info.st_dev,
                info.st_ino,
            ) != self.directory_identity or self.directory.is_symlink():
                return False
            if _daemon(self.context) != (self.endpoint, self.daemon_id):
                return False
            if self.cidfile.is_symlink() or not self.cidfile.is_file():
                return False
            cid = self.cidfile.read_text(encoding="ascii").strip()
            if not _ID.fullmatch(cid):
                return False

            def listed(kind: str, value: str) -> set[str]:
                output = _docker(
                    "--context",
                    self.context,
                    "ps",
                    "--all",
                    "--quiet",
                    "--no-trunc",
                    "--filter",
                    f"{kind}={value}",
                )
                return set(output.splitlines()) if output else set()

            by_id = listed("id", cid)
            by_label = listed("label", f"{_LABEL}={self.nonce}")
            by_name = listed("name", f"^/{self.name}$")
            if by_id != by_label or by_id != by_name or by_id not in (set(), {cid}):
                return False
            if by_id:
                details = _docker(
                    "--context",
                    self.context,
                    "inspect",
                    "--format",
                    '{{.Name}} {{index .Config.Labels "org.numbercompiler.validation-turn"}}',
                    cid,
                )
                if details != f"/{self.name} {self.nonce}":
                    return False
                _docker("--context", self.context, "rm", "--force", cid)
            if _daemon(self.context) != (self.endpoint, self.daemon_id):
                return False
            absent = not (
                listed("id", cid)
                or listed("label", f"{_LABEL}={self.nonce}")
                or listed("name", f"^/{self.name}$")
            )
            return absent and _daemon(self.context) == (self.endpoint, self.daemon_id)
        except (
            OSError,
            subprocess.SubprocessError,
            ValueError,
            RuntimeError,
            json.JSONDecodeError,
        ):
            return False


def run_colima_turn(
    fence: ColimaFence,
    image: str,
    command: tuple[str, ...],
    cwd: Path,
    lock: Path,
    output: Path,
    *,
    slot: float = 900,
    mounts: tuple[tuple[Path, str, bool], ...] = (),
    guard_lock: Path | None = None,
    expected_lock_identity: tuple[int, int] | None = None,
    completed_guard: Callable[[GuardResult], None] | None = None,
) -> int:
    """Run one offline guest and retain the lease until its container retires."""
    return run_short_turn(
        fence.argv(image, command, mounts=mounts),
        cwd,
        lock,
        output,
        slot=slot,
        external=True,
        extra_retired=fence.retired,
        before_launch=fence.check_ready,
        guard_lock=guard_lock,
        expected_lock_identity=expected_lock_identity,
        completed_guard=completed_guard,
    )
