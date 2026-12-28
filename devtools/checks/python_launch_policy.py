"""Check statically identifiable isolated Python subprocess arguments."""

from __future__ import annotations

import ast
from collections.abc import Mapping
from pathlib import Path


def _python_executable(node: ast.AST, systems: set[str], executables: set[str]) -> bool:
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        return Path(node.value).name.startswith(("python", "pypy"))
    if isinstance(node, ast.Attribute):
        return (
            isinstance(node.value, ast.Name)
            and node.value.id in systems
            and node.attr == "executable"
        )
    if isinstance(node, ast.Name):
        return node.id in executables or node.id in {
            "python",
            "interpreter",
            "installed",
            "installed_python",
        }
    if (
        isinstance(node, ast.Call)
        and isinstance(node.func, ast.Name)
        and node.func.id == "str"
        and len(node.args) == 1
    ):
        return _python_executable(node.args[0], systems, executables)
    return False


def _leading_flags(elements: list[ast.expr], shared: set[str]) -> set[str]:
    flags: set[str] = set()
    skip_value = False
    for item in elements:
        if skip_value:
            skip_value = False
            continue
        if isinstance(item, ast.Starred) and isinstance(item.value, ast.Name):
            if item.value.id in shared:
                flags.update(("-I", "-B"))
                continue
            break
        if not isinstance(item, ast.Constant) or not isinstance(item.value, str):
            break
        value = item.value
        if value in ("-m", "-c", "--") or not value.startswith("-"):
            break
        flags.add(value)
        if value in ("-X", "-W"):
            skip_value = True
    return flags


def isolated_python_launches(
    root: Path, sources: Mapping[Path, ast.Module]
) -> tuple[str, ...]:
    """Reject missing -B in direct, statically identified isolated launches.

    Compiler include flags and historical argument records are not launches.
    Dynamic argv that cannot be resolved locally remains outside this check.
    """
    violations: list[str] = []
    for path, module in sources.items():
        modules = {"subprocess"}
        functions: set[str] = set()
        systems: set[str] = {"sys"}
        executables: set[str] = set()
        flags: set[str] = set()
        assignments: dict[str, list[ast.AST]] = {}
        for node in ast.walk(module):
            if isinstance(node, ast.Import):
                systems.update(
                    a.asname or a.name for a in node.names if a.name == "sys"
                )
                modules.update(
                    a.asname or a.name for a in node.names if a.name == "subprocess"
                )
            elif isinstance(node, ast.ImportFrom):
                if node.module == "sys":
                    executables.update(
                        a.asname or a.name for a in node.names if a.name == "executable"
                    )
                if node.module == "subprocess":
                    functions.update(
                        a.asname or a.name
                        for a in node.names
                        if a.name in {"run", "Popen", "check_call", "check_output"}
                    )
                if node.module == "devtools.checks.guard_output":
                    flags.update(
                        a.asname or a.name
                        for a in node.names
                        if a.name == "PYTHON_ISOLATED_FLAGS"
                    )
            elif isinstance(node, ast.Assign):
                for target in node.targets:
                    if isinstance(target, ast.Name):
                        assignments.setdefault(target.id, []).append(node.value)
            elif (
                isinstance(node, ast.AnnAssign)
                and isinstance(node.target, ast.Name)
                and node.value is not None
            ):
                assignments.setdefault(node.target.id, []).append(node.value)
        flags.difference_update(assignments)
        for node in ast.walk(module):
            if not isinstance(node, ast.Call) or not node.args:
                continue
            func = node.func
            launch = (isinstance(func, ast.Name) and func.id in functions) or (
                isinstance(func, ast.Attribute)
                and isinstance(func.value, ast.Name)
                and func.value.id in modules
                and func.attr in {"run", "Popen", "check_call", "check_output"}
            )
            if not launch:
                continue
            argument = node.args[0]
            candidates = (
                assignments.get(argument.id, [])
                if isinstance(argument, ast.Name)
                else [argument]
            )
            for argv in candidates:
                if (
                    not isinstance(argv, (ast.List, ast.Tuple))
                    or not argv.elts
                    or not _python_executable(argv.elts[0], systems, executables)
                ):
                    continue
                leading = _leading_flags(argv.elts[1:], flags)
                if "-I" in leading and "-B" not in leading:
                    violations.append(
                        f"{path.relative_to(root).as_posix()}:{node.lineno}: isolated Python launch requires -B"
                    )
    return tuple(sorted(set(violations)))
