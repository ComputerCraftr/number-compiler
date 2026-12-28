"""Whole-repository authored-source structural policy checks.

The checks are intentionally iterative: the rule prohibiting direct and mutual
Python recursion applies to the checker itself as well as production code.
"""

from __future__ import annotations

import ast
import os
import sys
from collections.abc import Generator, Mapping
from contextlib import contextmanager
from dataclasses import dataclass
from importlib.util import resolve_name as resolve_import_name
from pathlib import Path
from time import perf_counter

from devtools.checks import source_discovery
from number_compiler.kernels._native_build import (
    NATIVE_HEADER_SUFFIXES,
    NATIVE_SOURCE_SUFFIXES,
)
from verified_tooling.source_ast.structural_catalog import Limits, physical_lines

MAX_SOURCE_LINES = Limits().file_lines
# Isabelle theories are authored source and share the physical line cap.  The
# Python call-graph checker remains intentionally limited to Python modules.
SOURCE_SUFFIXES = (
    frozenset({".py", ".pyi", ".thy", ".ML", ".sml"})
    | NATIVE_SOURCE_SUFFIXES
    | NATIVE_HEADER_SUFFIXES
)
SOURCE_FILENAMES = frozenset({"ROOT", "ROOTS"})
_PROFILE_ENV = "NUMBER_COMPILER_POLICY_PROFILE"


def _profile_enabled() -> bool:
    return os.environ.get(_PROFILE_ENV, "").lower() in {"1", "true", "yes"}


@contextmanager
def _profile_stage(name: str, *, detail: str = "") -> Generator[None, None, None]:
    """Report optional flushed timings without changing the policy JSON."""
    if not _profile_enabled():
        yield
        return
    suffix = f" {detail}" if detail else ""
    started = perf_counter()
    print(f"policy-profile: {name}:start{suffix}", file=sys.stderr, flush=True)
    try:
        yield
    except BaseException:
        elapsed = perf_counter() - started
        print(
            f"policy-profile: {name}:failed seconds={elapsed:.3f}",
            file=sys.stderr,
            flush=True,
        )
        raise
    elapsed = perf_counter() - started
    print(
        f"policy-profile: {name}:complete seconds={elapsed:.3f}",
        file=sys.stderr,
        flush=True,
    )


def _profile_counts(name: str, counts: Mapping[str, int]) -> None:
    if not _profile_enabled():
        return
    rendered = " ".join(f"{key}={value}" for key, value in counts.items())
    print(f"policy-profile: {name} {rendered}", file=sys.stderr, flush=True)


@dataclass(frozen=True, slots=True)
class FunctionInfo:
    key: str
    module: str
    qualname: str
    name: str
    parent_qualname: str
    class_qualname: str | None
    node: ast.FunctionDef | ast.AsyncFunctionDef | ast.Lambda


def _module_name(root: Path, path: Path) -> str:
    root = Path(root).resolve()
    path = Path(path).resolve()
    rel = path.relative_to(root).with_suffix("")
    parts = list(rel.parts)
    if parts and parts[0] == "src" and len(parts) >= 2:
        parts = parts[1:]
    if parts and parts[-1] == "__init__":
        parts.pop()
    return ".".join(parts)


def _iter_python_files(root: Path) -> tuple[Path, ...]:
    return tuple(
        path for path in source_discovery.authored_files(root) if path.suffix == ".py"
    )


def parsed_python_sources(root: Path) -> dict[Path, ast.Module]:
    """Parse a fresh repository snapshot for one aggregate policy report."""
    return {
        path: ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        for path in _iter_python_files(root)
    }


@dataclass(frozen=True, slots=True)
class _PolicySnapshot:
    authored_files: tuple[Path, ...]
    source_line_counts: dict[Path, int]
    parsed_python: dict[Path, ast.Module]
    python_offsets: dict[Path, tuple[int, ...]]
    wildcard_imports: tuple[str, ...]


def _policy_snapshot(root: Path) -> _PolicySnapshot:
    """Read and parse one authored-source snapshot for aggregate policy checks."""
    from devtools.checks.python_clones import line_offsets
    from verified_tooling.source_ast.python_source import parse_source
    from verified_tooling.source_ast.python_structure import inspect_parsed

    wildcards: list[str] = []
    files = source_discovery.authored_files(root)
    offsets: dict[Path, tuple[int, ...]] = {}
    counts: dict[Path, int] = {}
    parsed: dict[Path, ast.Module] = {}
    for path in files:
        if path.suffix not in SOURCE_SUFFIXES and path.name not in SOURCE_FILENAMES:
            continue
        raw = path.read_bytes()
        counts[path] = physical_lines(raw)
        if path.suffix not in {".py", ".pyi"}:
            raw.decode("utf-8")
            continue
        name = path.relative_to(root).as_posix()
        # Full occurrence spans are needed for guarded launches and findings.
        # A clean snapshot parses every module once, including stubs.
        receipt = None
        if name in {
            "devtools/checks/guard_output.py",
            "devtools/checks/installed_distribution.py",
            "devtools/checks/package_release.py",
        }:
            tree, receipt = parse_source(name, raw)
        else:
            tree = ast.parse(raw.decode("utf-8-sig"), filename=name)
        if any(isinstance(n, ast.alias) and n.name == "*" for n in ast.walk(tree)):
            if receipt is None:
                tree, receipt = parse_source(name, raw)
            for finding in inspect_parsed(raw, tree, receipt).findings:
                if finding.metric == "wildcard":
                    wildcards.append(f"{name}: wildcard import from {finding.label}")
        if path.suffix == ".py":
            offsets[path] = line_offsets(raw)
            parsed[path] = tree
    return _PolicySnapshot(files, counts, parsed, offsets, tuple(wildcards))


def physical_line_count(path: Path) -> int:
    """Use the shared CR/LF/CRLF definition for every authored language."""
    raw = path.read_bytes()
    raw.decode("utf-8")
    return physical_lines(raw)


def source_line_violations(
    root: Path,
    limit: int = MAX_SOURCE_LINES,
    *,
    authored_files: tuple[Path, ...] | None = None,
    line_counts: Mapping[Path, int] | None = None,
) -> tuple[tuple[str, int], ...]:
    """Check physical line counts for all discovered authored source files."""
    root = Path(root).resolve()
    violations: list[tuple[str, int]] = []
    for path in (
        source_discovery.authored_files(root)
        if authored_files is None
        else authored_files
    ):
        rel = path.relative_to(root)
        if path.suffix not in SOURCE_SUFFIXES and path.name not in SOURCE_FILENAMES:
            continue
        lines = (
            line_counts[path]
            if line_counts is not None and path in line_counts
            else physical_line_count(path)
        )
        if lines > int(limit):
            violations.append((rel.as_posix(), lines))
    return tuple(violations)


def isabelle_session_option_violations(
    root: Path, *, authored_sources: tuple[Path, ...] | None = None
) -> tuple[str, ...]:
    """Reject per-session execution settings that bypass the shared policy."""
    from devtools.checks.isabelle_registry import root_files
    from devtools.checks.isabelle_syntax import root_option_assignments

    theory_root = Path(root) / "proofs" / "isabelle"
    if not theory_root.is_dir():
        return ()
    policy_settings = {"threads", "parallel_proofs", "timeout", "timeout_scale"}
    violations: list[str] = []
    for registration in root_files(theory_root, authored_sources=authored_sources):
        options = root_option_assignments(registration.read_text(encoding="utf-8"))
        for option in options:
            if option.name in policy_settings:
                violations.append(
                    f"{registration.relative_to(root)}:{option.line}: session option "
                    f"{option.name}={option.value} overrides shared policy"
                )
    return tuple(violations)


def validation_entrypoint_violations(
    root: Path,
    parsed_sources: Mapping[Path, ast.Module] | None = None,
) -> tuple[str, ...]:
    from devtools.checks.validation_entrypoints import (
        validation_entrypoint_violations as inspect_entrypoints,
    )

    root = Path(root).resolve()
    sources = (
        parsed_sources if parsed_sources is not None else parsed_python_sources(root)
    )
    from devtools.checks.python_launch_policy import isolated_python_launches

    return tuple(
        sorted(
            (
                *inspect_entrypoints(
                    root, sources, lambda path: _module_name(root, path)
                ),
                *isolated_python_launches(root, sources),
            )
        )
    )


def _function_catalog(
    root: Path,
    parsed_sources: Mapping[Path, ast.Module] | None = None,
) -> tuple[
    dict[str, FunctionInfo],
    dict[str, dict[str, str]],
    dict[tuple[str, str], dict[str, str]],
    dict[tuple[str, str], dict[str, str]],
    dict[str, dict[str, tuple[str, str | None]]],
    dict[str, dict[str, list[ast.expr]]],
    dict[str, tuple[ast.Call, ...]],
]:
    functions: dict[str, FunctionInfo] = {}
    module_defs: dict[str, dict[str, str]] = {}
    scope_defs: dict[tuple[str, str], dict[str, str]] = {}
    class_defs: dict[tuple[str, str], dict[str, str]] = {}
    imports: dict[str, dict[str, tuple[str, str | None]]] = {}
    module_aliases: dict[str, dict[str, list[ast.expr]]] = {}
    calls: dict[str, list[ast.Call]] = {}

    sources = (
        parsed_sources if parsed_sources is not None else parsed_python_sources(root)
    )
    for path, tree in sorted(sources.items()):
        module = _module_name(root, path)
        package = module if path.name == "__init__.py" else module.rpartition(".")[0]
        module_defs.setdefault(module, {})
        imports.setdefault(module, {})
        module_aliases.setdefault(module, {})
        lambda_names: dict[ast.Lambda, tuple[str, ...]] = {}
        # Stack items carry lexical parent and enclosing class names.  Function
        # bodies are traversed, so nested functions are catalogued too.
        stack: list[tuple[ast.AST, str, str | None, str | None]] = [
            (tree, "", None, None)
        ]
        while stack:
            node, parent_qn, class_qn, active_function = stack.pop()
            if isinstance(node, (ast.Assign, ast.AnnAssign)) and isinstance(
                node.value, ast.Lambda
            ):
                targets = (
                    node.targets if isinstance(node, ast.Assign) else [node.target]
                )
                lambda_names[node.value] = tuple(
                    target.id for target in targets if isinstance(target, ast.Name)
                )
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda)):
                if active_function is not None and not isinstance(node, ast.Lambda):
                    expressions: list[ast.AST] = [
                        *node.decorator_list,
                        *node.args.defaults,
                        *(default for default in node.args.kw_defaults if default),
                    ]
                    if node.returns is not None:
                        expressions.append(node.returns)
                    expression_stack = expressions
                    while expression_stack:
                        expression = expression_stack.pop()
                        if isinstance(
                            expression,
                            (
                                ast.FunctionDef,
                                ast.AsyncFunctionDef,
                                ast.ClassDef,
                                ast.Lambda,
                            ),
                        ):
                            continue
                        if isinstance(expression, ast.Call):
                            calls[active_function].append(expression)
                        expression_stack.extend(ast.iter_child_nodes(expression))
                names = (
                    lambda_names.get(node, ())
                    if isinstance(node, ast.Lambda)
                    else (node.name,)
                )
                name = (
                    names[0] if names else f"<lambda@{node.lineno}:{node.col_offset}>"
                )
                qn = f"{parent_qn}.{name}" if parent_qn else name
                key = f"{module}:{qn}"
                info = FunctionInfo(key, module, qn, name, parent_qn, class_qn, node)
                functions[key] = info
                calls[key] = []
                for name in names:
                    scope_defs.setdefault((module, parent_qn), {})[name] = key
                    if class_qn is not None and parent_qn == class_qn:
                        class_defs.setdefault((module, class_qn), {})[name] = key
                    if not parent_qn:
                        module_defs[module][name] = key
                body = [node.body] if isinstance(node, ast.Lambda) else node.body
                for child in reversed(body):
                    stack.append((child, qn, class_qn, key))
                continue
            if isinstance(node, ast.ClassDef):
                qn = f"{parent_qn}.{node.name}" if parent_qn else node.name
                for child in reversed(node.body):
                    stack.append((child, qn, qn, None))
                continue
            if isinstance(node, ast.Call) and active_function is not None:
                calls[active_function].append(node)
            if active_function is None and not parent_qn:
                if isinstance(node, ast.Assign):
                    for target in node.targets:
                        for name, value in _assignment_bindings(target, node.value):
                            module_aliases[module].setdefault(name, []).append(value)
                elif isinstance(node, ast.AnnAssign) and node.value is not None:
                    for name, value in _assignment_bindings(node.target, node.value):
                        module_aliases[module].setdefault(name, []).append(value)
            import_scope = f"{module}:{parent_qn}" if parent_qn else module
            imports.setdefault(import_scope, {})
            if isinstance(node, ast.Import):
                for alias in node.names:
                    imports[import_scope][alias.asname or alias.name.split(".")[0]] = (
                        alias.name,
                        None,
                    )
            elif isinstance(node, ast.ImportFrom):
                base = node.module or ""
                if node.level:
                    try:
                        base = resolve_import_name("." * node.level + base, package)
                    except ImportError:
                        continue
                for alias in node.names:
                    if alias.name != "*":
                        imports[import_scope][alias.asname or alias.name] = (
                            base,
                            alias.name,
                        )
            for descendant in reversed(tuple(ast.iter_child_nodes(node))):
                stack.append((descendant, parent_qn, class_qn, active_function))
    return (
        functions,
        module_defs,
        scope_defs,
        class_defs,
        imports,
        module_aliases,
        {key: tuple(items) for key, items in calls.items()},
    )


def _resolve_name(
    info: FunctionInfo,
    name: str,
    module_defs: dict[str, dict[str, str]],
    scope_defs: dict[tuple[str, str], dict[str, str]],
    imports: dict[str, dict[str, tuple[str, str | None]]],
    module_aliases: dict[str, dict[str, list[ast.expr]]],
    scope_aliases: dict[tuple[str, str], dict[str, list[ast.expr]]],
    scope_bound: dict[tuple[str, str], set[str]],
) -> str | None:
    pending: list[tuple[str, str]] = [(info.qualname, name)]
    visited: set[tuple[str, str]] = set()
    while pending:
        qn, symbol = pending.pop()
        if (qn, symbol) in visited:
            continue
        visited.add((qn, symbol))
        if qn:
            local_import = imports.get(f"{info.module}:{qn}", {}).get(symbol)
            if local_import is not None:
                imported_module, imported_symbol = local_import
                if imported_symbol is not None:
                    target = module_defs.get(imported_module, {}).get(imported_symbol)
                    if target is not None:
                        return target
                continue
            is_class_scope = qn == info.class_qualname
            if not is_class_scope:
                target = scope_defs.get((info.module, qn), {}).get(symbol)
                if target is not None:
                    return target
                for value in scope_aliases.get((info.module, qn), {}).get(symbol, ()):
                    if isinstance(value, ast.Name):
                        pending.append((qn, value.id))
                if symbol in scope_bound.get((info.module, qn), set()):
                    continue
            if "." in qn:
                pending.append((qn.rsplit(".", 1)[0], symbol))
                continue
            pending.append(("", symbol))
            continue
        target = module_defs.get(info.module, {}).get(symbol)
        if target is not None:
            return target
        for value in module_aliases.get(info.module, {}).get(symbol, ()):
            if isinstance(value, ast.Name):
                pending.append(("", value.id))
        imported = imports.get(info.module, {}).get(symbol)
        if imported is not None and imported[1] is not None:
            mod, imported_symbol = imported
            assert imported_symbol is not None
            target = module_defs.get(mod, {}).get(imported_symbol)
            if target is not None:
                return target
    return None


def _resolve_import(
    info: FunctionInfo,
    name: str,
    imports: dict[str, dict[str, tuple[str, str | None]]],
) -> tuple[str, str | None] | None:
    """Find an import binding in the current lexical scope chain."""
    qn = info.qualname
    while True:
        imported = imports.get(f"{info.module}:{qn}", {}).get(name)
        if imported is not None:
            return imported
        if "." not in qn:
            break
        qn = qn.rsplit(".", 1)[0]
    return imports.get(info.module, {}).get(name)


def _assignment_bindings(
    target: ast.expr,
    value: ast.expr,
) -> list[tuple[str, ast.expr]]:
    """Pair statically destructured names with their assigned expressions."""
    bindings: list[tuple[str, ast.expr]] = []
    pending: list[tuple[ast.expr, ast.expr]] = [(target, value)]
    while pending:
        current_target, current_value = pending.pop()
        if isinstance(current_target, ast.Name):
            bindings.append((current_target.id, current_value))
            continue
        if isinstance(current_target, ast.Starred):
            continue
        if (
            isinstance(current_target, (ast.List, ast.Tuple))
            and isinstance(current_value, (ast.List, ast.Tuple))
            and len(current_target.elts) == len(current_value.elts)
        ):
            pending.extend(zip(current_target.elts, current_value.elts, strict=True))
    return bindings


def _name_aliases(name: str, aliases: dict[str, list[ast.expr]]) -> set[str]:
    """Return names reachable through direct local name aliases."""
    names: set[str] = set()
    pending = [name]
    while pending:
        current = pending.pop()
        if current in names:
            continue
        names.add(current)
        for value in aliases.get(current, ()):
            if isinstance(value, ast.Name):
                pending.append(value.id)
    return names


def _target_names(target: ast.expr) -> set[str]:
    names: set[str] = set()
    pending: list[ast.expr] = [target]
    while pending:
        node = pending.pop()
        if isinstance(node, ast.Name):
            names.add(node.id)
        elif isinstance(node, ast.Starred):
            pending.append(node.value)
        elif isinstance(node, (ast.List, ast.Tuple)):
            pending.extend(node.elts)
    return names


def _pattern_names(pattern: ast.pattern) -> set[str]:
    names: set[str] = set()
    pending: list[ast.AST] = [pattern]
    while pending:
        node = pending.pop()
        if isinstance(node, (ast.MatchAs, ast.MatchStar)) and node.name:
            names.add(node.name)
        elif isinstance(node, ast.MatchMapping) and node.rest:
            names.add(node.rest)
        pending.extend(ast.iter_child_nodes(node))
    return names


def _call_aliases(
    info: FunctionInfo,
) -> tuple[dict[str, list[ast.expr]], set[str], dict[ast.Call, frozenset[str]]]:
    """Resolve local callable aliases without treating parameters as globals."""
    args = info.node.args
    bound = {arg.arg for arg in (*args.posonlyargs, *args.args, *args.kwonlyargs)}
    bound.update(arg.arg for arg in (args.vararg, args.kwarg) if arg is not None)
    declared_global: set[str] = set()
    declared_nonlocal: set[str] = set()
    aliases: dict[str, list[ast.expr]] = {}
    comprehension_bindings: dict[ast.Call, frozenset[str]] = {}
    body = [info.node.body] if isinstance(info.node, ast.Lambda) else info.node.body
    pending: list[tuple[ast.AST, frozenset[str]]] = [
        (node, frozenset()) for node in body
    ]
    while pending:
        node, comprehension_bound = pending.pop()
        if isinstance(
            node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Lambda)
        ):
            continue
        if isinstance(
            node, (ast.ListComp, ast.SetComp, ast.GeneratorExp, ast.DictComp)
        ):
            operations: list[tuple[ast.AST, frozenset[str]]] = []
            current = set(comprehension_bound)
            for generator in node.generators:
                operations.append((generator.iter, frozenset(current)))
                current.update(_target_names(generator.target))
                operations.extend(
                    (condition, frozenset(current)) for condition in generator.ifs
                )
            operations.extend(
                (child, frozenset(current))
                for child in ast.iter_child_nodes(node)
                if isinstance(child, ast.expr)
            )
            pending.extend(reversed(operations))
            continue
        if isinstance(node, ast.ExceptHandler):
            if node.name:
                bound.add(node.name)
            if node.type is not None:
                pending.append((node.type, comprehension_bound))
            handler_names = frozenset((node.name,)) if node.name else frozenset[str]()
            handler_bound = comprehension_bound | handler_names
            pending.extend((child, handler_bound) for child in reversed(node.body))
            continue
        if isinstance(node, ast.Match):
            pending.append((node.subject, comprehension_bound))
            for case in reversed(node.cases):
                pattern_bound = _pattern_names(case.pattern)
                bound.update(pattern_bound)
                case_bound = comprehension_bound | pattern_bound
                pending.extend((child, case_bound) for child in reversed(case.body))
                if case.guard is not None:
                    pending.append((case.guard, case_bound))
            continue
        if isinstance(node, ast.IfExp):
            pending.append((node.body, comprehension_bound))
            pending.append((node.orelse, comprehension_bound))
            continue
        if isinstance(node, ast.Call):
            comprehension_bindings[node] = comprehension_bound
        if isinstance(node, ast.Global):
            declared_global.update(node.names)
            continue
        if isinstance(node, ast.Nonlocal):
            declared_nonlocal.update(node.names)
            continue
        if isinstance(node, ast.comprehension):
            # Comprehension targets live in the comprehension's implicit scope.
            pending.extend((condition, comprehension_bound) for condition in node.ifs)
            pending.append((node.iter, comprehension_bound))
            continue
        if isinstance(node, ast.Assign):
            for target in node.targets:
                for name, value in _assignment_bindings(target, node.value):
                    aliases.setdefault(name, []).append(value)
        elif (
            isinstance(node, (ast.AnnAssign, ast.NamedExpr)) and node.value is not None
        ):
            for name, value in _assignment_bindings(node.target, node.value):
                aliases.setdefault(name, []).append(value)
        if isinstance(node, ast.Name) and isinstance(node.ctx, (ast.Store, ast.Del)):
            bound.add(node.id)
        pending.extend(
            (child, comprehension_bound) for child in ast.iter_child_nodes(node)
        )
    bound.difference_update(declared_global | declared_nonlocal)
    return aliases, bound, comprehension_bindings


def recursion_cycles(
    root: Path,
    *,
    parsed_sources: Mapping[Path, ast.Module] | None = None,
) -> tuple[tuple[str, ...], ...]:
    """Return exact statically-resolved direct/mutual recursion SCCs."""
    (
        functions,
        module_defs,
        scope_defs,
        class_defs,
        imports,
        module_aliases,
        calls,
    ) = _function_catalog(root, parsed_sources)
    graph: dict[str, set[str]] = {key: set() for key in functions}
    lambda_keys = {
        info.node: key
        for key, info in functions.items()
        if isinstance(info.node, ast.Lambda)
    }
    analyses: dict[
        str, tuple[dict[str, list[ast.expr]], set[str], dict[ast.Call, frozenset[str]]]
    ] = {}
    scope_aliases: dict[tuple[str, str], dict[str, list[ast.expr]]] = {}
    scope_bound: dict[tuple[str, str], set[str]] = {}
    functions_by_scope = {
        (info.module, info.qualname): key for key, info in functions.items()
    }
    active_scopes: set[str] = set()
    for key, info in functions.items():
        if not calls[key]:
            continue
        active_scopes.add(key)
        parent = info.parent_qualname
        while parent:
            parent_key = functions_by_scope.get((info.module, parent))
            if parent_key is not None:
                active_scopes.add(parent_key)
            parent = parent.rpartition(".")[0]

    for key in active_scopes:
        info = functions[key]
        analysis = _call_aliases(info)
        analyses[key] = analysis
        scope_aliases[(info.module, info.qualname)] = analysis[0]
        scope_bound[(info.module, info.qualname)] = analysis[1]
    for key in active_scopes:
        if not calls[key]:
            continue
        info = functions[key]
        aliases, bound, comprehension_bindings = analyses[key]
        for call in calls[key]:
            call_bound = bound | comprehension_bindings.get(call, frozenset())
            pending = [call.func]
            visited: set[ast.expr] = set()
            while pending:
                fn = pending.pop()
                if fn in visited:
                    continue
                visited.add(fn)
                if (
                    isinstance(fn, ast.Name)
                    and fn.id in aliases
                    and fn.id not in comprehension_bindings.get(call, frozenset())
                ):
                    for alias in aliases[fn.id]:
                        if isinstance(alias, ast.Name) and alias.id == fn.id:
                            target = _resolve_call(
                                info,
                                alias,
                                aliases,
                                call_bound,
                                module_defs,
                                scope_defs,
                                class_defs,
                                imports,
                                lambda_keys,
                                module_aliases,
                                scope_aliases,
                                scope_bound,
                            )
                            if target in graph:
                                graph[key].add(target)
                        else:
                            pending.append(alias)
                    continue
                if isinstance(fn, ast.NamedExpr):
                    pending.append(fn.value)
                    continue
                if isinstance(fn, ast.IfExp):
                    pending.append(fn.body)
                    pending.append(fn.orelse)
                    continue
                target = _resolve_call(
                    info,
                    fn,
                    aliases,
                    call_bound,
                    module_defs,
                    scope_defs,
                    class_defs,
                    imports,
                    lambda_keys,
                    module_aliases,
                    scope_aliases,
                    scope_bound,
                )
                if target in graph:
                    graph[key].add(target)

    return policy_cycles(graph)


def _resolve_call(
    info: FunctionInfo,
    fn: ast.expr,
    aliases: dict[str, list[ast.expr]],
    bound: set[str],
    module_defs: dict[str, dict[str, str]],
    scope_defs: dict[tuple[str, str], dict[str, str]],
    class_defs: dict[tuple[str, str], dict[str, str]],
    imports: dict[str, dict[str, tuple[str, str | None]]],
    lambda_keys: dict[ast.Lambda, str],
    module_aliases: dict[str, dict[str, list[ast.expr]]],
    scope_aliases: dict[tuple[str, str], dict[str, list[ast.expr]]],
    scope_bound: dict[tuple[str, str], set[str]],
) -> str | None:
    target: str | None = None
    if isinstance(fn, ast.Name):
        if fn.id not in bound:
            target = _resolve_name(
                info,
                fn.id,
                module_defs,
                scope_defs,
                imports,
                module_aliases,
                scope_aliases,
                scope_bound,
            )
    elif isinstance(fn, ast.Lambda):
        target = lambda_keys.get(fn)
    elif isinstance(fn, ast.Attribute) and isinstance(fn.value, ast.Name):
        owner = fn.value.id
        owner_names = _name_aliases(owner, aliases)
        receiver = None
        if info.parent_qualname == info.class_qualname:
            arguments = (*info.node.args.posonlyargs, *info.node.args.args)
            static = not isinstance(info.node, ast.Lambda) and any(
                isinstance(decorator, ast.Name) and decorator.id == "staticmethod"
                for decorator in info.node.decorator_list
            )
            if arguments and not static:
                receiver = arguments[0].arg
        receiver_names: set[str] = set()
        if receiver and receiver in owner_names:
            receiver_names.add(receiver)
        if receiver in aliases and owner == receiver:
            receiver_names.discard(receiver)
        class_name = (
            info.class_qualname.rsplit(".", 1)[-1] if info.class_qualname else None
        )
        class_name_match = (
            class_name is not None
            and class_name in owner_names
            and class_name not in bound
        )
        if info.class_qualname is not None and (receiver_names or class_name_match):
            target = class_defs.get((info.module, info.class_qualname), {}).get(fn.attr)
        else:
            if owner not in bound:
                target = class_defs.get((info.module, owner), {}).get(fn.attr)
            for owner_name in sorted(owner_names):
                if owner_name == owner and owner in bound:
                    continue
                imported = _resolve_import(info, owner_name, imports)
                if imported is not None and imported[1] is None:
                    target = module_defs.get(imported[0], {}).get(fn.attr)
                    if target is not None:
                        break
    return target


def policy_cycles(graph: dict[str, set[str]]) -> tuple[tuple[str, ...], ...]:
    """Report only cyclic components of the resolved Python call graph."""
    from verified_tooling.algorithms.graph_scc import strongly_connected_components

    return tuple(
        sorted(
            tuple(sorted(group))
            for group in strongly_connected_components(graph)
            if len(group) > 1 or any(node in graph[node] for node in group)
        )
    )


def repository_policy_report(root: Path) -> dict[str, object]:
    from dataclasses import asdict

    from devtools.checks.border_registry_policy import border_registry_violations
    from devtools.checks.ownership_policy import ownership_policy_violations
    from devtools.checks.package_contracts import package_violations
    from devtools.checks.proof_source_policy import proof_source_violations
    from devtools.checks.python_clones import (
        MIN_CLONE_NODES,
        MIN_CLONE_STATEMENTS,
        MIN_SINGLE_STATEMENT_OPERATIONS,
        duplicate_bodies,
    )

    root = Path(root).resolve()
    with _profile_stage("snapshot"):
        snapshot = _policy_snapshot(root)
    parsed_sources = snapshot.parsed_python
    _profile_counts(
        "snapshot-counts",
        {
            "authored_files": len(snapshot.authored_files),
            "source_files": len(snapshot.source_line_counts),
            "python_modules": len(parsed_sources),
        },
    )
    with _profile_stage("source-and-session"):
        line_violations = source_line_violations(
            root,
            authored_files=snapshot.authored_files,
            line_counts=snapshot.source_line_counts,
        )
        session_violations = isabelle_session_option_violations(
            root, authored_sources=snapshot.authored_files
        )
    with _profile_stage("ownership"):
        ownership_violations = snapshot.wildcard_imports + ownership_policy_violations(
            root,
            parsed_sources=parsed_sources,
            authored_sources=snapshot.authored_files,
        )
    with _profile_stage("entrypoints"):
        entrypoint_violations = validation_entrypoint_violations(root, parsed_sources)
    with _profile_stage("semantic-names"):
        from devtools.checks.semantic_name_policy import semantic_name_violations

        semantic_violations = semantic_name_violations(root, parsed_sources)
        border_violations = border_registry_violations(root, parsed_sources)
    with _profile_stage("recursion", detail=f"modules={len(parsed_sources)}"):
        cycles = recursion_cycles(root, parsed_sources=parsed_sources)
    with _profile_stage("clones", detail=f"modules={len(parsed_sources)}"):
        duplicate_groups = duplicate_bodies(
            root,
            parsed_sources,
            offsets=snapshot.python_offsets,
            profile_callback=(lambda counts: _profile_counts("clone-progress", counts))
            if _profile_enabled()
            else None,
        )
    duplicate_sites = tuple(
        tuple(asdict(site) for site in group) for group in duplicate_groups
    )
    with _profile_stage("package", detail=f"modules={len(parsed_sources)}"):
        package_issues = package_violations(
            root,
            parsed_sources=parsed_sources,
            module_paths=tuple(parsed_sources),
        )
    return {
        "max_source_lines": MAX_SOURCE_LINES,
        "clone_minimum_expression_statement_nodes": MIN_CLONE_NODES,
        "clone_minimum_statements": MIN_CLONE_STATEMENTS,
        "clone_minimum_single_statement_operations": MIN_SINGLE_STATEMENT_OPERATIONS,
        "source_line_violations": line_violations,
        "proof_source_violations": proof_source_violations(
            root, sources=snapshot.authored_files, parsed_sources=parsed_sources
        ),
        "isabelle_session_option_violations": session_violations,
        "ownership_violations": ownership_violations,
        "validation_entrypoint_violations": entrypoint_violations,
        "semantic_name_violations": semantic_violations,
        "border_registry_violations": border_violations,
        "recursion_cycles": cycles,
        "duplicate_bodies": duplicate_sites,
        "package_violations": package_issues,
    }


__all__ = [
    "MAX_SOURCE_LINES",
    "SOURCE_FILENAMES",
    "SOURCE_SUFFIXES",
    "isabelle_session_option_violations",
    "physical_line_count",
    "recursion_cycles",
    "repository_policy_report",
    "source_line_violations",
    "validation_entrypoint_violations",
]


def main() -> int:
    """Report all structural failures without mutating source."""
    import gc
    import json

    from devtools.paths import repository_root

    # This one-shot CLI keeps the entire parsed tree alive across all passes.
    # Avoid rescanning millions of live nodes during temporary allocations.
    was_enabled = gc.isenabled()
    try:
        gc.disable()
        report = repository_policy_report(repository_root())
    finally:
        if was_enabled:
            gc.enable()
    print(json.dumps(report, indent=2))
    return int(
        bool(
            report["proof_source_violations"]
            or report["source_line_violations"]
            or report["isabelle_session_option_violations"]
            or report["ownership_violations"]
            or report["validation_entrypoint_violations"]
            or report["semantic_name_violations"]
            or report["border_registry_violations"]
            or report["recursion_cycles"]
            or report["duplicate_bodies"]
            or report["package_violations"]
        )
    )


if __name__ == "__main__":
    from devtools.runs import run_reported

    raise SystemExit(run_reported(main))
