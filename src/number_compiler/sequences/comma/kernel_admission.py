"""Shared immutable kernel release admission and artifact digest checks."""

from __future__ import annotations

from dataclasses import dataclass

KERNEL_RELEASE_SCOPE = "kernel-release"


@dataclass(frozen=True, slots=True)
class KernelInstanceAdmission:
    artifact_sha256: str
    instance_id: str
    theorem_id: str
    contract_id: str
    claims: frozenset[str]
    scope: str


def valid_artifact_digest(digest: str) -> bool:
    return (
        type(digest) is str
        and len(digest) == 64
        and all(character in "0123456789abcdef" for character in digest)
    )
