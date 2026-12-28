"""Authenticate a failed 3.14 installer-created venv without deleting it."""

from __future__ import annotations

import base64
import csv
import hashlib
import json
import os
import re
import shutil
import stat
import venv
from email.parser import BytesParser
from pathlib import Path
from types import SimpleNamespace
from typing import Any

from devtools.maintenance.historical_reports import checked, git, read
from number_compiler.arithmetic.contracts.input_validation import string_keyed_mapping

# SHA-256 of LF-normalized CPython v3.14.10 upstream venv scripts.
_TEMPLATES = {
    "common/activate": "22f58a87e8aceeed2510a1a51e11ebfabd4af3dbc8b0a5d3bfdcd23485e2cbb7",
    "common/activate.fish": "2bcbb64b5d7bb78f5ec87cbd134cc39e98186dd77627b6548261ae67f4fea6df",
    "common/Activate.ps1": "5048933e070dfd063dcff5ab368ddface38ad296ec9795a49259e66333c086b3",
    "posix/activate.csh": "cd18b4f8ce4c1cc1fbd88ac81042d2c603fc652d8b4775d88858e6519a3cbdb2",
}


def _require(condition: object, message: str) -> None:
    if not condition:
        raise ValueError(message)


def _digest(path: Path) -> str:
    """Hash a stable, single-link regular file without following the last link."""
    before = checked(path)
    descriptor = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        opened = os.fstat(descriptor)
        _require(os.path.samestat(before, opened), "file changed before hashing")
        with os.fdopen(descriptor, "rb", closefd=False) as stream:
            result = hashlib.file_digest(stream, "sha256").hexdigest()
        after = os.fstat(descriptor)
        _require(
            (
                before.st_dev,
                before.st_ino,
                before.st_size,
                before.st_mtime_ns,
                before.st_ctime_ns,
            )
            == (
                after.st_dev,
                after.st_ino,
                after.st_size,
                after.st_mtime_ns,
                after.st_ctime_ns,
            )
            and os.path.samestat(after, path.lstat()),
            "file changed during hashing",
        )
        return result
    finally:
        os.close(descriptor)


def verified_templates(stage: Path) -> dict[Path, str]:
    executable = shutil.which("python3.14")
    if executable is None:
        raise ValueError("verified Python 3.14 venv templates unavailable")
    prefix = Path(executable).resolve(strict=True).parent.parent
    candidates = (
        prefix / "lib/python3.14/venv/scripts",
        prefix
        / "Frameworks/Python.framework/Versions/3.14/lib/python3.14/venv/scripts",
    )
    roots = [item for item in candidates if item.is_dir()]
    if len(roots) != 1:
        raise ValueError("verified Python 3.14 template root unavailable")
    templates: dict[Path, str] = {}
    for name, expected in _TEMPLATES.items():
        source = roots[0] / name
        data = source.read_bytes()
        _require(
            hashlib.sha256(data.replace(b"\r\n", b"\n")).hexdigest() == expected,
            "Python venv template differs from v3.14.10",
        )
        target = stage / "bin" / source.name
        context = SimpleNamespace(
            env_dir=str(stage),
            env_name=stage.name,
            prompt=stage.name,
            bin_name="bin",
            env_exe=str(stage / "bin/python"),
            script_path=str(source),
        )
        rendered = (
            venv.EnvBuilder().replace_variables(data.decode("utf-8"), context).encode()
        )
        checked(target)
        _require(target.read_bytes() == rendered, "venv activation script changed")
        templates[target] = expected
    return templates


def _cfg(stage: Path) -> dict[str, str]:
    path = stage / "pyvenv.cfg"
    checked(path)
    result: dict[str, str] = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        key, sep, value = line.partition("=")
        key = key.strip()
        if not sep or not key or key in result:
            raise ValueError("invalid venv configuration")
        result[key] = value.strip()
    _require(
        result.get("version") == "3.14.10"
        and result.get("include-system-site-packages") == "false",
        "venv version or isolation differs",
    )
    _require(
        result.get("command", "").endswith(" -m venv " + str(stage)),
        "venv creation path differs",
    )
    return result


def _metadata(record: Path) -> tuple[str, str]:
    path = record.parent / "METADATA"
    checked(path)
    message = BytesParser().parsebytes(path.read_bytes(), headersonly=True)
    names, versions = message.get_all("Name", []), message.get_all("Version", [])
    if (
        len(names) != 1
        or len(versions) != 1
        or type(names[0]) is not str
        or type(versions[0]) is not str
    ):
        raise ValueError("invalid installed distribution identity")
    return names[0].lower().replace("_", "-"), versions[0]


def _record_files(
    stage: Path, site: Path
) -> tuple[set[Path], dict[str, str], dict[str, Path]]:
    records = tuple(sorted(site.glob("*.dist-info/RECORD")))
    identities = {_metadata(record)[0]: record for record in records}
    _require(
        len(records) == 2 and set(identities) == {"pip", "number-compiler"},
        "unknown installed distributions",
    )
    allowed: set[Path] = set()
    provenance: dict[str, str] = {}
    for name, record in identities.items():
        checked(record)
        provenance[name] = _digest(record)
        with record.open(newline="", encoding="utf-8") as stream:
            for row in csv.reader(stream):
                if len(row) != 3 or not row[0] or Path(row[0]).is_absolute():
                    raise ValueError("invalid installed RECORD entry")
                target = Path(os.path.abspath(site / row[0]))
                if (
                    not target.is_relative_to(stage)
                    or target in allowed
                    or target.resolve(strict=True) != target
                ):
                    raise ValueError(
                        "duplicate, linked or external installed RECORD entry"
                    )
                info = checked(target)
                if row[1]:
                    digest = (
                        base64.urlsafe_b64encode(bytes.fromhex(_digest(target)))
                        .decode()
                        .rstrip("=")
                    )
                    _require(
                        row[1] == "sha256=" + digest and row[2] == str(info.st_size),
                        "installed RECORD hash differs",
                    )
                elif row[2] or (
                    target != record
                    and (
                        target.suffix != ".pyc"
                        or target.parent.name != "__pycache__"
                        or ".cpython-314" not in target.name
                    )
                ):
                    raise ValueError("unverified non-bytecode RECORD entry")
                allowed.add(target)
        _require(record in allowed, "installed RECORD self entry missing")
    return allowed, provenance, identities


def review(repository: Path, scope: Path, stage: Path) -> dict[str, Any]:
    """Return a compact exact venv inventory for the directory journal."""
    repository = repository.resolve(strict=True)
    stage = stage.absolute()
    _require(
        stage.parent == scope
        and stage.name == "environment"
        and stage.resolve(strict=True) == stage,
        "linked venv root",
    )
    package = scope.parent
    run = package.parents[2]
    _require(
        package.name == "package_release"
        and package.parent.name == "checks"
        and package.parent.parent.name in ("package-native", "package-pure")
        and run.parent == repository / "results/runs",
        "unsupported venv location",
    )
    match = re.fullmatch(
        r"number-compiler-python-([0-9a-f]{8})-(?:[a-z0-9]{8}|[0-9]{8}T[0-9]{6}Z)",
        run.name,
    )
    if match is None:
        raise ValueError("unrecognized historical venv run")
    manifest_path = run / "manifest.json"
    manifest_digest = _digest(manifest_path)
    manifest = read(manifest_path)
    source = string_keyed_mapping(manifest.get("git_source_before"))
    if source is None:
        raise ValueError("historical source is missing")
    _require(
        source == manifest.get("git_source_after")
        and source.get("git_dirty") is False
        and manifest.get("git_identity_unchanged") is True
        and manifest.get("outcome") == "failed"
        and all(
            manifest.get(k) is False
            for k in ("reusable", "cacheable", "acceptance_verified")
        ),
        "run is reusable or source is unverified",
    )
    commit = source.get("git_commit")
    if (
        type(commit) is not str
        or re.fullmatch(r"[0-9a-f]{40}", commit) is None
        or not commit.startswith(match.group(1))
    ):
        raise ValueError("source commit differs from run")
    _require(
        git(
            repository,
            "rev-parse",
            "--verify",
            "refs/retention/source/" + commit + "^{commit}",
        )
        == commit
        and git(repository, "rev-parse", commit + "^{tree}") == source.get("git_tree")
        and git(repository, "rev-parse", "HEAD") != commit,
        "source pin, tree or current guard differs",
    )
    git(repository, "merge-base", "--is-ancestor", commit, "origin/main")
    locks = git(repository, "ls-tree", "-r", commit, "--", "pyproject.toml", "uv.lock")
    _require(bool(locks), "source locks unavailable")
    source_root = Path(str(manifest.get("source_root")))
    _require(
        source_root.is_absolute()
        and source_root.name == "worktree-" + commit[:12]
        and source_root.parent.name.startswith("number-compiler-acceptance-")
        and not os.path.lexists(source_root),
        "source worktree is live or unbound",
    )
    kind = package.parent.parent.name
    receipt_path = run / (kind + ".json")
    receipt_digest = _digest(receipt_path)
    receipt = read(receipt_path)
    _require(
        receipt.get("outcome") == "completed"
        and receipt.get("child_returncode") == 0
        and receipt.get("cleanup_confirmed") is True
        and receipt.get("git_source_before") == source
        and receipt.get("git_source_after") == source,
        "installer receipt differs",
    )
    verification_path = package / "verification.json"
    verification_digest = _digest(verification_path)
    verification = read(verification_path)
    wheel_name = verification.get("wheel")
    if (
        type(wheel_name) is not str
        or Path(wheel_name).name != wheel_name
        or not wheel_name.startswith("number_compiler-")
        or not wheel_name.endswith(".whl")
        or verification.get("installed_python") != str(stage / "bin/python")
    ):
        raise ValueError("wheel or installed interpreter differs")
    wheel = package / wheel_name
    checked(wheel)
    _require(_digest(wheel) == verification.get("wheel_sha256"), "wheel digest differs")
    cfg = _cfg(stage)
    tools = string_keyed_mapping(manifest.get("tool_versions"))
    _require(
        tools is not None and tools.get("python") == "3.14.10",
        "bootstrap version differs",
    )
    _require(
        Path(cfg.get("home", "")).resolve(strict=False)
        == Path(cfg.get("executable", "")).resolve(strict=False).parent,
        "bootstrap home differs",
    )
    templates = verified_templates(stage)
    site = stage / "lib/python3.14/site-packages"
    _require(
        site.is_dir() and site.resolve(strict=True) == site, "site-packages is linked"
    )
    allowed, records, record_paths = _record_files(stage, site)
    allowed.update(templates)
    allowed.update({stage / ".gitignore", stage / "pyvenv.cfg"})
    ignore = stage / ".gitignore"
    checked(ignore)
    _require(
        ignore.read_bytes()
        == b"# Created by venv; see https://docs.python.org/3/library/venv.html\n*\n",
        "venv gitignore differs",
    )
    links = {"python": "python3.14", "python3": "python3.14", "𝜋thon": "python3.14"}
    seen_links: set[str] = set()
    rows: dict[str, list[Any]] = {}
    directories = {stage, stage / "include"}
    for path in allowed:
        directories.update(
            parent for parent in path.parents if parent.is_relative_to(stage)
        )

    def failure(error: OSError) -> None:
        raise error

    for current, dirs, files in os.walk(stage, followlinks=False, onerror=failure):
        for path in [Path(current) / name for name in dirs + files] + (
            [stage] if Path(current) == stage else []
        ):
            info = path.lstat()
            _require(info.st_uid == os.getuid(), "unowned venv entry")
            if not stat.S_ISDIR(info.st_mode):
                _require(info.st_nlink == 1, "hard-linked venv entry")
            content: str = ""
            if stat.S_ISLNK(info.st_mode):
                _require(
                    path.parent == stage / "bin" and path.name not in seen_links,
                    "unexpected venv link",
                )
                content = os.readlink(path)
                if path.name == "python3.14":
                    _require(
                        Path(content).is_absolute()
                        and Path(content).resolve(strict=False)
                        == Path(cfg.get("executable", "")).resolve(strict=False),
                        "bootstrap link differs",
                    )
                else:
                    _require(
                        path.name in links and content == links[path.name],
                        "nonstandard venv link",
                    )
                seen_links.add(path.name)
            elif stat.S_ISDIR(info.st_mode):
                _require(
                    path in directories or path == stage / "bin",
                    "unrelated venv directory",
                )
            elif stat.S_ISREG(info.st_mode):
                if path.name == ".DS_Store":
                    _require(
                        32 <= info.st_size <= 16 * 1024 * 1024
                        and path.read_bytes()[:8] == b"\x00\x00\x00\x01Bud1",
                        "invalid Finder metadata",
                    )
                else:
                    _require(path in allowed, "unrelated venv file")
                content = _digest(path)
            else:
                raise ValueError("special venv entry")
            after = path.lstat()
            _require(
                (
                    info.st_dev,
                    info.st_ino,
                    info.st_mode,
                    info.st_size,
                    info.st_mtime_ns,
                    info.st_ctime_ns,
                )
                == (
                    after.st_dev,
                    after.st_ino,
                    after.st_mode,
                    after.st_size,
                    after.st_mtime_ns,
                    after.st_ctime_ns,
                ),
                "venv entry changed during review",
            )
            rows[str(path.relative_to(stage))] = [
                info.st_dev,
                info.st_ino,
                info.st_mode,
                info.st_uid,
                info.st_gid,
                info.st_nlink,
                info.st_size,
                info.st_mtime_ns,
                info.st_ctime_ns,
                info.st_blocks * 512,
                content,
            ]
    _require(seen_links == {*links, "python3.14"}, "standard venv links missing")
    for relative, row in rows.items():
        if stat.S_ISDIR(row[2]):
            now = (stage / relative).lstat()
            _require(
                [now.st_dev, now.st_ino, now.st_mode, now.st_mtime_ns, now.st_ctime_ns]
                == [row[0], row[1], row[2], row[7], row[8]],
                "venv directory changed during review",
            )
    for name, path in record_paths.items():
        _require(
            records[name] == _digest(path), "installed RECORD changed during review"
        )
    _require(
        _digest(manifest_path) == manifest_digest
        and _digest(receipt_path) == receipt_digest
        and _digest(verification_path) == verification_digest
        and _digest(wheel) == verification.get("wheel_sha256"),
        "venv provenance changed during review",
    )
    encoded = json.dumps(
        rows, sort_keys=True, separators=(",", ":"), ensure_ascii=True
    ).encode()
    return {
        "source": source,
        "locks": locks,
        "manifest_sha256": manifest_digest,
        "package_receipt_sha256": receipt_digest,
        "verification_sha256": verification_digest,
        "wheel_sha256": verification["wheel_sha256"],
        "records": records,
        "template_sha256": dict(_TEMPLATES),
        "template_origin": "https://github.com/python/cpython/tree/v3.14.10/Lib/venv/scripts",
        "identity": rows["."][:2],
        "entries": len(rows),
        "allocated": sum(row[9] for row in rows.values()),
        "logical": sum(row[6] for row in rows.values() if stat.S_ISREG(row[2])),
        "digest": hashlib.sha256(encoded).hexdigest(),
        "bootstrap_origin": "https://github.com/python/cpython/blob/v3.14.10/Lib/venv/__init__.py",
        "fresh_validation_required": True,
        "valid_acceptance": False,
    }
