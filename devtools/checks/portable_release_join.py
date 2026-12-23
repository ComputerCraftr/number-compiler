"""Verify relocated release evidence against independently supplied SHA-256 pins.

Archive layout contains runs/<receipt-id>/ and origins/<receipt-id>.json.
This audit verifies historical bytes and does not issue a new acceptance receipt.
"""

from __future__ import annotations

import argparse
import hashlib
import io
import json
import os
import stat
import zipfile
from collections import Counter
from pathlib import Path, PurePosixPath
from typing import Any


def read_safe(root: Path, relative: str) -> bytes:
    rel = PurePosixPath(relative)
    if (
        not relative
        or rel.is_absolute()
        or any(p in (".", "..") for p in relative.split("/"))
    ):
        raise ValueError("unsafe relative evidence path")
    flags = os.O_RDONLY | os.O_NOFOLLOW
    opened: list[int] = []
    try:
        directory = os.open(root, flags | os.O_DIRECTORY)
        opened.append(directory)
        for part in rel.parts[:-1]:
            directory = os.open(part, flags | os.O_DIRECTORY, dir_fd=directory)
            opened.append(directory)
        fd = os.open(rel.parts[-1], flags | os.O_NONBLOCK, dir_fd=directory)
        opened.append(fd)
        before = os.fstat(fd)
        if not stat.S_ISREG(before.st_mode):
            raise ValueError("evidence path is not a regular file")
        with os.fdopen(os.dup(fd), "rb") as stream:
            data = stream.read()
        after = os.fstat(fd)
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
            raise ValueError("evidence changed during read")
        return data
    except OSError as exc:
        raise ValueError("unsafe or missing evidence path") from exc
    finally:
        for fd in reversed(opened):
            os.close(fd)


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def pinned_json(root: Path, path: str, pin: str) -> dict[str, Any]:
    payload = read_safe(root, path)
    if digest(payload) != pin:
        raise ValueError("evidence digest mismatch")
    value = json.loads(payload)
    if type(value) is not dict:
        raise ValueError("expected object")
    return value


def origin_path(root: Path, name: str) -> str:
    """Select one origin layout without silently accepting ambiguity."""
    if Path(name).name != name or name in ("", ".", ".."):
        raise ValueError("unsafe receipt identifier")
    candidates = [
        f"{directory}/{name}.json" for directory in ("origins", "lane-origins")
    ]
    present = [candidate for candidate in candidates if (root / candidate).exists()]
    if len(present) != 1:
        raise ValueError("missing or ambiguous lane origin")
    return present[0]


def verify(
    root: Path, join: str, join_pin: str, python_origin_pin: str, proof_origin_pin: str
) -> dict[str, Any]:
    root = root.resolve(strict=True)
    record = pinned_json(root, join, join_pin)
    if (
        record.get("acceptance_verified") is not True
        or record.get("outcome") != "completed"
    ):
        raise ValueError("join was not accepted")
    steps = [s for s in record.get("steps", []) if s.get("name") == "release-lane-join"]
    if len(steps) != 1 or steps[0].get("outcome") != "joined":
        raise ValueError("missing unique joined lanes")
    step = steps[0]
    origins: dict[str, dict[str, Any]] = {}
    for lane, key, pin in (
        ("python", "python_receipt", python_origin_pin),
        ("proofs", "proof_receipt", proof_origin_pin),
    ):
        name = step[key]
        if type(name) is not str or Path(name).name != name or name in ("", ".", ".."):
            raise ValueError("unsafe receipt identifier")
        origin = pinned_json(root, origin_path(root, name), pin)
        manifest_pin = step[
            "python_manifest_sha256" if lane == "python" else "proof_manifest_sha256"
        ]
        manifest = pinned_json(root, f"runs/{name}/manifest.json", manifest_pin)
        if (
            origin.get("schema") != 1
            or origin.get("lane") != lane
            or origin.get("run_directory") != name
            or origin.get("manifest_sha256") != manifest_pin
            or origin.get("source") != step.get("source")
            or manifest.get("git_source_before") != step.get("source")
            or manifest.get("acceptance_verified") is not True
            or manifest.get("outcome") != "completed"
        ):
            raise ValueError("lane origin or manifest mismatch")
        validation = origin.get("validation")
        if type(validation) is not dict or validation.get("source") != step.get(
            "source"
        ):
            raise ValueError("invalid lane validation")
        artifacts = validation.get("artifacts")
        if type(artifacts) is not list or not artifacts:
            raise ValueError("missing artifact inventory")
        for item in artifacts:
            if type(item) is not dict or digest(
                read_safe(root, f"runs/{name}/{item['path']}")
            ) != item.get("sha256"):
                raise ValueError("relocated artifact digest mismatch")
        origins[lane] = origin
    python = origins["python"]["validation"]
    proof = origins["proofs"]["validation"]
    if python.get("wheels") != step.get("python_wheels") or proof.get(
        "exports"
    ) != step.get("proof_exports"):
        raise ValueError("join inventory differs from authenticated origins")
    # The independently pinned original proof origin was issued only after
    # the historical full-scope catalog check. The pinned join reproduces
    # that exact inventory. Do not substitute the checkout's current catalog.
    exports: dict[str, str] = {}
    names: set[str] = set()
    for item in proof["exports"]:
        name, package_path = item["name"], item["package_path"]
        if (
            type(name) is not str
            or not name
            or type(package_path) is not str
            or not package_path.startswith("kernels/")
            or any(part in ("", ".", "..") for part in package_path.split("/"))
            or name in names
            or package_path in exports
        ):
            raise ValueError("invalid proof export catalog")
        payload = read_safe(root, f"runs/{step['proof_receipt']}/{item['path']}")
        if digest(payload) != item["sha256"]:
            raise ValueError("proof export changed")
        names.add(name)
        exports[package_path] = digest(payload)
    if not names:
        raise ValueError("empty authenticated proof export inventory")
    for kind in ("native", "pure"):
        wheel = python["wheels"][kind]
        relative = f"runs/{step['python_receipt']}/{wheel['path']}"
        payload = read_safe(root, relative)
        if digest(payload) != wheel["sha256"]:
            raise ValueError("wheel digest mismatch")
        try:
            with zipfile.ZipFile(io.BytesIO(payload)) as archive:
                members = Counter(archive.namelist())
                for package_path, expected in exports.items():
                    member = f"number_compiler/{package_path}"
                    if members[member] != 1 or digest(archive.read(member)) != expected:
                        raise ValueError("wheel proof resource mismatch")
        except zipfile.BadZipFile as exc:
            raise ValueError("invalid wheel") from exc

    return {
        "source": step["source"],
        "python_receipt": step["python_receipt"],
        "proof_receipt": step["proof_receipt"],
        "join_sha256": join_pin,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("--join", required=True, help="relative join manifest path")
    parser.add_argument("--join-sha256", required=True)
    parser.add_argument("--python-origin-sha256", required=True)
    parser.add_argument("--proof-origin-sha256", required=True)
    args = parser.parse_args()
    print(
        json.dumps(
            verify(
                args.root,
                args.join,
                args.join_sha256,
                args.python_origin_sha256,
                args.proof_origin_sha256,
            ),
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
