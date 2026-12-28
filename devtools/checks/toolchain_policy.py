"""Validate Python tool pins against the generated validation constraints."""

from __future__ import annotations

import importlib.metadata
import platform
import re
import subprocess
import sys
import tomllib
from collections.abc import Callable, Generator
from contextlib import ExitStack, contextmanager
from pathlib import Path

from packaging.requirements import InvalidRequirement, Requirement
from packaging.utils import canonicalize_name

from devtools.checks.host_platform import host_platform
from devtools.runs import EvidenceRun
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list,
    string_keyed_mapping,
)

_TARGET_PATTERN = re.compile(
    r"^# Target: CPython (?P<python>[0-9]+\.[0-9]+\.[0-9]+) / "
    r"(?P<system>[A-Za-z]+) (?P<machine>[A-Za-z0-9_]+)$"
)
_EXACT_PIN_PATTERN = re.compile(r"==(?P<version>[^,*!=<>\s]+)\Z")
_PYTHON_RELEASE_PATTERN = re.compile(r"(?P<major>[0-9]+)\.(?P<minor>[0-9]+)\.[0-9]+\Z")

VersionReader = Callable[[str], str]


def _exact_requirement(raw: object) -> tuple[str, str] | None:
    if not isinstance(raw, str):
        return None
    try:
        requirement = Requirement(raw)
    except InvalidRequirement:
        return None
    if requirement.marker is not None and not requirement.marker.evaluate():
        return None
    specifiers = tuple(requirement.specifier)
    if len(specifiers) != 1 or specifiers[0].operator != "==":
        return None
    match = _EXACT_PIN_PATTERN.fullmatch(str(specifiers[0]))
    if match is None:
        return None
    return canonicalize_name(requirement.name), match.group("version")


def _declared_tool_pins(root: Path) -> tuple[dict[str, str], list[str]]:
    errors: list[str] = []
    project_path = root / "pyproject.toml"
    try:
        project_data: object = tomllib.loads(project_path.read_text(encoding="utf-8"))
    except (OSError, tomllib.TOMLDecodeError) as error:
        return {}, [f"cannot read pyproject.toml: {error}"]
    top = string_keyed_mapping(project_data)
    if top is None:
        return {}, ["pyproject.toml root must be a table"]
    project = string_keyed_mapping(top.get("project"))
    build_system = string_keyed_mapping(top.get("build-system"))
    if project is None or build_system is None:
        return {}, ["pyproject.toml must declare project and build-system tables"]

    dependencies: list[object] = []
    runtime_dependencies = project.get("dependencies", [])
    if not is_object_list(runtime_dependencies):
        errors.append("project.dependencies must be a list")
    else:
        dependencies.extend(runtime_dependencies)
    optional = string_keyed_mapping(project.get("optional-dependencies"))
    if optional is None:
        errors.append("project.optional-dependencies must be a table")
    else:
        for extra_name, raw_requirements in optional.items():
            if not is_object_list(raw_requirements):
                errors.append(f"optional dependency group {extra_name} must be a list")
                continue
            dependencies.extend(raw_requirements)
    build_requirements = build_system.get("requires")
    if not is_object_list(build_requirements):
        errors.append("build-system.requires must be a list")
    else:
        dependencies.extend(build_requirements)

    pins: dict[str, str] = {}
    for raw in dependencies:
        parsed = _exact_requirement(raw)
        if parsed is None:
            errors.append(f"tool dependency must have one exact version pin: {raw!r}")
            continue
        name, version = parsed
        previous = pins.get(name)
        if previous is not None and previous != version:
            errors.append(
                f"conflicting exact pins for {name}: {previous} and {version}"
            )
        else:
            pins[name] = version
    return pins, errors


def _constraint_pins(path: Path) -> tuple[dict[str, str], str | None, list[str]]:
    errors: list[str] = []
    try:
        lines = path.read_text(encoding="utf-8").splitlines()
    except OSError as error:
        return {}, None, [f"cannot read constraints file: {error}"]
    target: str | None = None
    pins: dict[str, str] = {}
    for line_number, line in enumerate(lines, start=1):
        stripped = line.strip()
        if not stripped:
            continue
        if stripped.startswith("#"):
            if stripped.startswith("# Target:"):
                if target is not None:
                    errors.append("constraints file declares multiple targets")
                target = stripped
            continue
        parsed = _exact_requirement(stripped)
        if parsed is None:
            errors.append(f"constraints line {line_number} is not an exact pin")
            continue
        name, version = parsed
        if name in pins:
            errors.append(f"constraints file contains duplicate package {name}")
            continue
        pins[name] = version
    if target is None:
        errors.append("constraints file must declare one validation target")
    elif _TARGET_PATTERN.fullmatch(target) is None:
        errors.append("constraints target comment has an unsupported format")
    return pins, target, errors


def _python_release_line(version: str) -> tuple[int, int] | None:
    """Identify a stable release line while retaining patch-level provenance."""
    match = _PYTHON_RELEASE_PATTERN.fullmatch(version)
    if match is None:
        return None
    return int(match.group("major")), int(match.group("minor"))


def python_toolchain_violations(
    root: Path,
    *,
    version_reader: VersionReader = importlib.metadata.version,
    python_version: str | None = None,
    implementation: str | None = None,
    system: str | None = None,
    machine: str | None = None,
) -> tuple[str, ...]:
    """Compare declared exact pins, the target lock and installed distributions."""
    resolved_root = root.resolve()
    declared, errors = _declared_tool_pins(resolved_root)
    host = host_platform(system, machine)
    actual_runtime = (
        platform.python_version() if python_version is None else python_version,
        platform.python_implementation() if implementation is None else implementation,
        *host,
    )
    actual_line = _python_release_line(actual_runtime[0])
    matching: list[dict[str, str]] = []
    for path in sorted((resolved_root / "devtools/typing").glob("constraints-*.txt")):
        pins, target, lock_errors = _constraint_pins(path)
        errors.extend(f"{path.name}: {error}" for error in lock_errors)
        target_match = _TARGET_PATTERN.fullmatch(target or "")
        if target_match is None:
            continue
        expected_host = host_platform(
            target_match.group("system"), target_match.group("machine")
        )
        expected_runtime = (
            target_match.group("python"),
            "CPython",
            *expected_host,
        )
        if (
            host.system in {"macos", "linux"}
            and host.machine in {"arm64", "x86_64"}
            and actual_line is not None
            and actual_line == _python_release_line(expected_runtime[0])
            and actual_runtime[1:] == expected_runtime[1:]
        ):
            matching.append(pins)
    if len(matching) != 1:
        errors.append(
            "validation locks must select exactly one target for runtime "
            f"{actual_runtime!r}; found {len(matching)}"
        )
        return tuple(errors)
    locked = matching[0]
    for name, version in declared.items():
        if locked.get(name) != version:
            errors.append(
                f"constraints pin for {name} does not match pyproject.toml ({version})"
            )

    for name, expected in sorted(locked.items()):
        try:
            installed = version_reader(name)
        except importlib.metadata.PackageNotFoundError:
            installed = "unavailable"
        except ValueError as error:
            errors.append(f"cannot read installed version for {name}: {error}")
            continue
        if installed != expected:
            errors.append(
                f"installed {name} version {installed} does not match {expected}"
            )
    return tuple(errors)


def quality_toolchain_violations(root: Path) -> tuple[str, ...]:
    """Check the shared strict baseline and the repository's locked tools."""
    violations = python_toolchain_violations(root)
    try:
        with shared_quality_configs(root):
            pass
    except (
        OSError,
        ValueError,
        TypeError,
        KeyError,
        AttributeError,
        subprocess.SubprocessError,
    ) as error:
        return (*violations, f"invalid Python quality overlay: {error}")
    return violations


@contextmanager
def shared_quality_configs(
    root: Path,
) -> Generator[tuple[Path, Path, Path], None, None]:
    """Keep shared configurations alive while guarded consumers run."""
    from verified_tooling.quality import presets

    root = root.resolve(strict=True)
    tracked = (
        subprocess.check_output(("git", "ls-files", "-z"), cwd=root, timeout=30)
        .decode("utf-8")
        .split("\0")
    )
    staged: dict[str, bytes] = {}
    for name in (presets.MANIFEST, ".clang-format", ".clang-tidy", ".clangd"):
        path = root / name
        if path.is_symlink():
            raise ValueError(f"pending native policy is linked: {name}")
        if path.is_file():
            staged[name] = path.read_bytes()
    presets.guard(
        set(tracked) - {""}, (root / "pyproject.toml").read_bytes(), python_only=staged
    )
    with presets.configured(root) as paths:
        yield paths


@contextmanager
def shared_quality_admission(
    run: EvidenceRun,
) -> Generator[tuple[Path, Path, Path] | None, None, None]:
    """Record configuration rejection before any quality worker can start."""
    with ExitStack() as stack:
        try:
            configs = stack.enter_context(shared_quality_configs(run.root))
        except (
            OSError,
            ValueError,
            TypeError,
            KeyError,
            AttributeError,
            subprocess.SubprocessError,
        ) as error:
            run.record(
                {
                    "name": "python-toolchain",
                    "outcome": "failed",
                    "violations": [f"invalid Python quality overlay: {error}"],
                }
            )
            yield None
            return
        yield configs


def shared_ruff_commands(
    executable: str, config: Path
) -> tuple[tuple[str, tuple[str, ...]], ...]:
    """Check the whole repository, excluding only the separately owned gitlink."""
    prefix = (executable, "-m", "ruff")
    policy = ("--config", str(config), "--extend-exclude", "verified_tooling", ".")
    return (
        ("ruff", (*prefix, "check", *policy)),
        ("format", (*prefix, "format", "--check", *policy)),
    )


def mypy_settings(config: Path) -> tuple[str, ...]:
    """Use the validation interpreter for mypy, including its versioned ast API."""
    version = f"{sys.version_info.major}.{sys.version_info.minor}"
    return ("--config-file", str(config), "--python-version", version)


def shared_mypy_command(executable: str, config: Path) -> tuple[str, ...]:
    """Check the established authored Python roots with the pinned strict preset."""
    return (
        executable,
        "-m",
        "mypy",
        *mypy_settings(config),
        "--python-executable",
        executable,
        "src",
        "tests",
        "devtools",
    )
