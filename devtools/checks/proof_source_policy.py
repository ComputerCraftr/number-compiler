"""Keep proof inputs clone-local, including helpers outside the proof tree."""

from __future__ import annotations

import ast
import os
import re
from collections.abc import Mapping
from pathlib import Path, PureWindowsPath

from devtools.checks.dependency_graph import import_targets
from devtools.checks.source_discovery import authored_files

_WHEEL_READERS = {
    "devtools/maintenance/installed_payload_retirement.py",
    "devtools/maintenance/functional_wheel_retirement.py",
    "tests/repository/test_installed_payload_retirement.py",
    "tests/repository/test_functional_wheel_retirement.py",
    "devtools/checks/acceptance_native.py",
    "devtools/checks/installed_distribution.py",
    "tests/repository/test_acceptance_native_stage.py",
    "tests/repository/test_installed_contents.py",
    "tests/repository/test_release_lanes.py",
}
_ARCHIVE = re.compile(
    r"\b(?:zipimport|unpack_archive|unzip|gunzip|extractall|bsdtar|7z)\b"
    r"|\.zip\b(?!\s*\()|\b(?:curl|wget)\b|\b(?:urllib\.request|urlretrieve|urlopen)\b",
    re.I,
)
_EXTERNAL = re.compile(
    r"https?://|/(?:tmp|Users|home|private/tmp|var/tmp|Volumes)/|~/|\bDownloads\b"
    r"|\b(?:runpy|importlib|httpx|urlopen)\b"
    r"|\b(?:exec|__import__|system|home)\s*\(",
    re.I,
)
_ARCHIVE_SUFFIXES = {".zip", ".pyz", ".tar", ".tgz", ".gz", ".xz", ".7z"}


def _proof_owned(name: str) -> bool:
    return name.startswith(("proofs/", "devtools/verification/")) or (
        name.startswith("devtools/checks/")
        and any(part in name for part in ("isabelle", "proof", "certificate"))
    )


def _call_name(func: ast.expr, aliases: dict[str, str]) -> str:
    parts: list[str] = []
    while isinstance(func, ast.Attribute):
        parts.append(func.attr)
        func = func.value
    if isinstance(func, ast.Name):
        parts.append(aliases.get(func.id, func.id))
    return ".".join(reversed(parts))


def _outside_path(
    expr: ast.expr, names: set[str], root: Path, aliases: dict[str, str]
) -> bool:
    pending = [expr]
    while pending:
        part = pending.pop()
        if isinstance(part, ast.Name) and part.id in names:
            return True
        if isinstance(part, ast.Constant) and isinstance(part.value, str):
            value = part.value
            if value in {"/dev/null", "/proc/cpuinfo"}:
                continue
            if (
                value.startswith(("~/", "file://"))
                or PureWindowsPath(value).drive
                or not Path(os.path.normpath(root / value)).is_relative_to(root)
            ):
                return True
        elif isinstance(part, ast.BinOp) and isinstance(part.op, (ast.Div, ast.Add)):
            pending.extend((part.left, part.right))
        elif isinstance(part, ast.JoinedStr):
            pending.extend(part.values[:1])
        elif isinstance(part, ast.FormattedValue):
            pending.append(part.value)
        elif isinstance(part, ast.Call):
            name = _call_name(part.func, aliases)
            if name in {
                "Path.home",
                "pathlib.Path.home",
                "os.getenv",
                "os.environ.get",
            }:
                return True
            if name in {
                "Path",
                "pathlib.Path",
                "os.path.join",
                "os.path.expanduser",
                "str",
            }:
                pending.extend(part.args)
            elif isinstance(part.func, ast.Attribute) and part.func.attr in {
                "resolve",
                "expanduser",
                "joinpath",
                "absolute",
            }:
                pending.append(part.func.value)
                pending.extend(part.args)
        elif (
            isinstance(part, ast.Subscript)
            and _call_name(part.value, aliases) == "os.environ"
        ):
            return True
    return False


def _python_input(
    tree: ast.Module, path: Path, root: Path, name: str, owned: bool
) -> bool:
    denied = {"zipimport", "urllib.request", "shutil.unpack_archive"}
    if name not in _WHEEL_READERS:
        denied.add("zipfile")
    if name not in {
        "devtools/maintenance/artifact_retention.py",
        "tests/repository/test_artifact_retention.py",
    }:
        denied.add("tarfile")
    if owned:
        denied.update({"requests", "importlib", "runpy", "httpx"})
    package = path.relative_to(root).parent.parts
    fixture = name.startswith(("tests/", "devtools/benchmarks/"))
    aliases: dict[str, str] = {}
    scopes: list[tuple[ast.AST, set[str], dict[str, str]]] = [(tree, set(), aliases)]
    while scopes:
        scope, names, aliases = scopes.pop()
        pending = [scope]
        while pending:
            node = pending.pop()
            if node is not scope and isinstance(
                node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)
            ):
                scopes.append((node, names.copy(), aliases.copy()))
                continue
            children = list(ast.iter_child_nodes(node))
            pending.extend(reversed(children))
            if isinstance(node, (ast.Import, ast.ImportFrom)):
                for imported in import_targets(node, package):
                    if imported in denied or imported.partition(".")[0] in denied:
                        return True
                for entry in node.names:
                    if isinstance(node, ast.ImportFrom):
                        aliases[entry.asname or entry.name] = (
                            f"{node.module}.{entry.name}"
                        )
                    elif entry.asname:
                        aliases[entry.asname] = entry.name
            if (
                (owned or fixture)
                and isinstance(node, (ast.Assign, ast.AnnAssign))
                and node.value is not None
            ):
                targets = (
                    node.targets if isinstance(node, ast.Assign) else [node.target]
                )
                for target in targets:
                    if isinstance(target, ast.Name):
                        if _outside_path(node.value, names, root, aliases):
                            names.add(target.id)
                        else:
                            names.discard(target.id)
            if not isinstance(node, ast.Call):
                continue
            call = _call_name(node.func, aliases)
            if (
                call
                in {
                    "subprocess.run",
                    "subprocess.call",
                    "subprocess.Popen",
                    "subprocess.check_output",
                    "subprocess.check_call",
                    "os.system",
                }
                and node.args
            ):
                command = node.args[0]
                if isinstance(command, (ast.Tuple, ast.List)) and command.elts:
                    command = command.elts[0]
                if isinstance(command, ast.Constant) and isinstance(command.value, str):
                    if Path(command.value.partition(" ")[0]).name in {
                        "unzip",
                        "gunzip",
                        "bsdtar",
                        "7z",
                        "curl",
                        "wget",
                    }:
                        return True
            if owned and call in {
                "exec",
                "__import__",
                "builtins.__import__",
                "os.system",
                "builtins.exec",
            }:
                return True
            if call in {
                "shutil.unpack_archive",
                "urllib.request.urlopen",
                "urllib.request.urlretrieve",
            } or call.endswith(".extractall"):
                return True
            if not (owned or fixture):
                continue
            if (
                call in {"__import__", "builtins.__import__", "importlib.import_module"}
                and node.args
            ):
                module = node.args[0]
                if (
                    isinstance(module, ast.Constant)
                    and isinstance(module.value, str)
                    and module.value.partition(".")[0] in denied
                ):
                    return True
            receiver: ast.expr | None = None
            mode: ast.expr | None = None
            if call in {"open", "io.open", "builtins.open"}:
                receiver = (
                    node.args[0]
                    if node.args
                    else next(
                        (item.value for item in node.keywords if item.arg == "file"),
                        None,
                    )
                )
                if len(node.args) > 1:
                    mode = node.args[1]
            elif isinstance(node.func, ast.Attribute) and node.func.attr in {
                "read_text",
                "read_bytes",
                "open",
            }:
                receiver = node.func.value
                if node.func.attr == "open" and node.args:
                    mode = node.args[0]
            if receiver is None:
                continue
            mode = next((k.value for k in node.keywords if k.arg == "mode"), mode)
            if (
                isinstance(mode, ast.Constant)
                and isinstance(mode.value, str)
                and mode.value.startswith(("w", "x", "a"))
            ):
                continue
            if (
                isinstance(receiver, ast.Constant)
                and isinstance(receiver.value, str)
                and Path(receiver.value).suffix in _ARCHIVE_SUFFIXES
            ):
                return True
            if _outside_path(receiver, names, root, aliases):
                return True
    return False


def proof_source_violations(
    root: Path,
    *,
    sources: tuple[Path, ...] | None = None,
    parsed_sources: Mapping[Path, ast.Module] | None = None,
) -> tuple[str, ...]:
    """Reject archive readers even when moved to an unrelated helper module."""
    root = root.resolve()
    problems: list[str] = []
    retired = root / "proofs/certificates"
    if retired.exists() or retired.is_symlink():
        problems.append("proofs/certificates is retired")
    paths = sources if sources is not None else authored_files(root)
    # Git discovery omits broken symlinks and links to directories.
    trees = ("proofs/", "devtools/verification/", "tests/", "devtools/benchmarks/")
    for prefix in trees:
        directory = root / prefix
        if directory.is_symlink():
            problems.append(f"{directory.relative_to(root)}: linked source tree")
        elif directory.is_dir():
            problems.extend(
                f"{p.relative_to(root)}: linked source input"
                for p in sorted(directory.rglob("*"))
                if p.is_symlink()
            )
    for path in paths:
        name = path.relative_to(root).as_posix()
        if name.startswith("proofs/certificates/") or name in {
            "devtools/checks/proof_source_policy.py",
            "tests/repository/test_proof_source_policy.py",
        }:
            continue
        owned = _proof_owned(name)
        suffix = path.suffix.lower()
        if suffix in _ARCHIVE_SUFFIXES:
            problems.append(f"{name}: archived input")
            continue
        if not owned and suffix not in {
            ".py",
            ".sh",
            ".bash",
            ".ml",
            ".thy",
            ".sml",
            ".c",
            ".cpp",
            ".yml",
            ".yaml",
            "",
        }:
            continue
        if path.is_symlink():
            if not name.startswith(trees):
                problems.append(f"{name}: linked helper")
            continue
        if suffix == ".py":
            parsed = parsed_sources.get(path) if parsed_sources is not None else None
            if parsed is None:
                parsed = ast.parse(path.read_bytes(), filename=str(path))
            if _python_input(parsed, path, root, name, owned):
                problems.append(f"{name}: external proof or fixture input")
            continue
        if suffix in {".c", ".cpp", ".h", ".hpp"}:
            # Native semantics belong to the Clang capture, never a scan of raw text.
            continue
        try:
            text = path.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            if owned:
                problems.append(f"{name}: binary proof input")
            continue
        if _ARCHIVE.search(text) or (owned and _EXTERNAL.search(text)):
            problems.append(f"{name}: external proof input mechanism")
    return tuple(problems)


def main() -> int:
    """Check proof sources independently from a clean checkout."""
    from devtools.paths import repository_root

    violations = proof_source_violations(repository_root())
    for problem in violations:
        print(problem)
    return int(bool(violations))


if __name__ == "__main__":
    from devtools.runs import run_reported

    raise SystemExit(run_reported(main))
