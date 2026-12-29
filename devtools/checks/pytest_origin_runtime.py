"""Check retained runtime trees and installed wheel content."""

from __future__ import annotations

import importlib.util
import marshal
import os
import stat
import sys
import types
from collections.abc import Callable, Mapping
from pathlib import Path

from devtools.checks.installed_distribution import wheel_package_bytes


def snapshot_runtime_tree(
    path: Path,
    *,
    ordinary: Callable[[Path], dict[str, object]],
    digest: Callable[[object], str],
) -> str:
    """Bind actual installed and tool payloads, including executable links."""
    if path.is_symlink() or not path.is_dir():
        raise ValueError("runtime root must be an ordinary directory")
    rows: list[object] = []
    directories: list[tuple[Path, os.stat_result]] = []

    def fail(error: OSError) -> None:
        raise error

    for directory, names, files in os.walk(path, followlinks=False, onerror=fail):
        base = Path(directory)
        names.sort()
        files.sort()
        info = base.lstat()
        directories.append((base, info))
        rows.append(
            (base.relative_to(path).as_posix(), "directory", stat.S_IMODE(info.st_mode))
        )
        for name in sorted(names):
            linked = base / name
            if linked.is_symlink():
                target = linked.resolve(strict=True)
                if not target.is_relative_to(path.resolve(strict=True)):
                    raise ValueError("runtime directory link escapes its bound tree")
                rows.append(
                    (
                        linked.relative_to(path).as_posix(),
                        "directory-symlink",
                        os.readlink(linked),
                        target.relative_to(path.resolve(strict=True)).as_posix(),
                    )
                )
                names.remove(name)
        for name in sorted(files):
            current = base / name
            relative = current.relative_to(path).as_posix()
            if current.is_symlink():
                target = current.resolve(strict=True)
                rows.append(
                    (relative, "symlink", os.readlink(current), ordinary(target))
                )
            else:
                rows.append((relative, "file", ordinary(current)))
    for base, before in directories:
        after = base.lstat()
        if (before.st_dev, before.st_ino, before.st_mtime_ns, before.st_ctime_ns) != (
            after.st_dev,
            after.st_ino,
            after.st_mtime_ns,
            after.st_ctime_ns,
        ):
            raise ValueError("runtime tree changed while binding")
    return digest(rows)


def check_bytecode(path: Path, package: Path, sources: Mapping[str, bytes]) -> None:
    """Accept interpreter-generated caches only when they compile the wheel source."""
    try:
        source = Path(importlib.util.source_from_cache(str(path)))
        relative = source.relative_to(package.parent).as_posix()
        data = sources[relative]
        choices = {
            Path(importlib.util.cache_from_source(str(source), optimization="")): 0,
            Path(importlib.util.cache_from_source(str(source), optimization="1")): 1,
            Path(importlib.util.cache_from_source(str(source), optimization="2")): 2,
        }
        optimization = choices[path]
        if path.stat().st_size > max(1_000_000, 16 * len(data) + 65_536):
            raise ValueError("oversized bytecode")
        raw = path.read_bytes()
        if len(raw) < 16 or raw[:4] != importlib.util.MAGIC_NUMBER:
            raise ValueError("invalid bytecode header")
        flags = int.from_bytes(raw[4:8], "little")
        if flags == 0:
            if (
                int.from_bytes(raw[8:12], "little")
                != int(source.stat().st_mtime) & 0xFFFFFFFF
                or int.from_bytes(raw[12:16], "little") != len(data) & 0xFFFFFFFF
            ):
                raise ValueError("stale bytecode")
        elif flags in (1, 3):
            if raw[8:16] != importlib.util.source_hash(data):
                raise ValueError("stale bytecode")
        else:
            raise ValueError("invalid bytecode flags")
        code = marshal.loads(raw[16:])
        if not isinstance(code, types.CodeType):
            raise ValueError("invalid bytecode payload")
        expected = compile(
            data, code.co_filename, "exec", dont_inherit=True, optimize=optimization
        )
        # CPython may mark the top-level code object as shared while writing
        # a pyc. That flag also shifts the reference indices of nested objects.
        # Compare the complete payload in both compiler-produced encodings.
        payload = raw[16:]
        if marshal.dumps(expected) != payload:
            shared = (expected,)
            if marshal.dumps(shared[0]) != payload:
                raise ValueError("bytecode differs from wheel source")
    except (
        KeyError,
        OSError,
        ValueError,
        TypeError,
        EOFError,
        SyntaxError,
        OverflowError,
    ) as exc:
        raise ValueError(f"invalid installed package bytecode: {path}") from exc


def verify_wheel_installed(
    wheel: Path,
    environment: Path,
    *,
    check_bytecode: Callable[[Path, Path, Mapping[str, bytes]], None],
) -> None:
    sites = tuple((environment / "lib").glob("python*/site-packages"))
    if len(sites) != 1 or sites[0].is_symlink():
        raise ValueError("installed wheel environment has no unique site-packages")
    package = sites[0] / "number_compiler"
    if package.is_symlink() or not package.is_dir():
        raise ValueError("installed package is not an ordinary directory")
    sources = wheel_package_bytes(wheel)
    for name, data in sources.items():
        path = sites[0] / name
        if path.is_symlink() or not path.is_file() or path.read_bytes() != data:
            raise ValueError("installed package differs from wheel")
    allowed_dirs = {package}
    for name in sources:
        parent = (sites[0] / name).parent
        while parent != package:
            allowed_dirs.add(parent)
            parent = parent.parent

    def fail(error: OSError) -> None:
        raise error

    for directory, names, files in os.walk(package, followlinks=False, onerror=fail):
        base = Path(directory)
        for name in names:
            child = base / name
            if child.is_symlink() or (
                child not in allowed_dirs and name != "__pycache__"
            ):
                raise ValueError("unexpected installed package directory")
        for name in files:
            path = base / name
            if path.is_symlink():
                raise ValueError("installed package contains a link")
            if path.relative_to(sites[0]).as_posix() not in sources:
                check_bytecode(path, package, sources)


def private_directory(path: Path) -> None:
    info = path.lstat()
    if (
        not stat.S_ISDIR(info.st_mode)
        or info.st_uid != os.geteuid()
        or stat.S_IMODE(info.st_mode) != 0o700
    ):
        raise ValueError("origin store must be an owned private directory")


def runner_roots() -> tuple[Path, Path]:
    from devtools.checks.pytest_resume_execution import python_installation_root

    return Path(sys.prefix).resolve(strict=True), python_installation_root(
        Path(sys.base_prefix)
    )


def check_interpreters(
    environment: Mapping[str, str],
    roots: Mapping[str, Path],
    installed: Mapping[str, str],
) -> None:
    for key, kind in installed.items():
        if key == "NUMBER_COMPILER_INSTALLED_COLLATZ_PYTHON" and key not in environment:
            continue
        if environment.get(key) != str(roots[kind] / "bin/python"):
            raise ValueError("worker environment differs from installed wheel pair")
