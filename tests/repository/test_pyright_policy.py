"""The strict type-check sweep has complete, deterministic source coverage."""

from __future__ import annotations

import hashlib
import json
import sys
import tomllib
from pathlib import Path

import pytest

from devtools.checks.pyright_policy import (
    MAX_PYRIGHT_BATCH_FILES,
    NODE_EXECUTABLE_ENV,
    PYRIGHT_OUTPUT_LIMIT_BYTES,
    diagnostics_are_clean,
    node_executable,
    pinned_pyright_version,
    pyright_batches,
    pyright_command,
    pyright_sources,
    validate_pyright_output,
)
from devtools.checks.pyright_runner import (
    acceptance_pyright_environment,
    capture_batch_diagnostics,
)
from devtools.checks.source_discovery import authored_files
from devtools.checks.toolchain_policy import (
    python_toolchain_violations,
    shared_quality_configs,
)
from number_compiler.arithmetic.contracts.input_validation import string_keyed_mapping
from tests.support.git_repositories import commit_fixture


def test_pyright_source_discovery_includes_untracked_and_excludes_generated(
    tmp_path: Path,
) -> None:
    root = tmp_path
    (root / ".gitignore").write_text("/results/\ndevtools/typing/node_modules/\n")
    for directory in ("src/pkg", "tests", "devtools", "docs"):
        (root / directory).mkdir(parents=True)
    (root / "src/pkg/tracked.py").write_text("VALUE: int = 1\n")
    (root / "tests/contract.pyi").write_text("VALUE: int\n")
    (root / "devtools/checked.py").write_text("VALUE: int = 2\n")
    (root / "devtools/typing/node_modules/generated.py").parent.mkdir(parents=True)
    (root / "devtools/typing/node_modules/generated.py").write_text("VALUE: int = 6\n")
    (root / "docs/ignored.py").write_text("VALUE: int = 3\n")
    (root / "results/generated.py").parent.mkdir(parents=True)
    (root / "results/generated.py").write_text("VALUE: int = 4\n")
    commit_fixture(root)
    (root / "tests/untracked.py").write_text("VALUE: int = 5\n")

    assert [path.relative_to(root).as_posix() for path in pyright_sources(root)] == [
        "devtools/checked.py",
        "src/pkg/tracked.py",
        "tests/contract.pyi",
        "tests/untracked.py",
    ]


def test_detached_pyright_config_uses_active_environment(tmp_path: Path) -> None:
    configured = tmp_path / ".venv"
    with pytest.raises(RuntimeError, match="interrupted"):
        with acceptance_pyright_environment(tmp_path):
            assert configured.samefile(sys.prefix)
            raise RuntimeError("interrupted")
    assert not configured.is_symlink()
    configured.mkdir()
    with pytest.raises(FileExistsError), acceptance_pyright_environment(tmp_path):
        pytest.fail("overwrote an existing environment")
    assert configured.is_dir()


def test_pyright_batches_are_sorted_bounded_and_lossless() -> None:
    paths = tuple(
        Path(f"src/file-{index:03d}.py")
        for index in range(2 * MAX_PYRIGHT_BATCH_FILES + 1)
    )
    batches = pyright_batches((*paths, paths[0]))

    assert tuple(map(len, batches)) == (
        MAX_PYRIGHT_BATCH_FILES,
        MAX_PYRIGHT_BATCH_FILES,
        1,
    )
    assert tuple(path for batch in batches for path in batch) == paths
    with pytest.raises(ValueError, match="batch maximum"):
        pyright_batches(paths, maximum=MAX_PYRIGHT_BATCH_FILES + 1)


def test_filesystem_source_discovery_ignores_private_node_modules(
    tmp_path: Path,
) -> None:
    (tmp_path / "devtools/typing/node_modules/pyright").mkdir(parents=True)
    (tmp_path / "devtools/typing/node_modules/pyright/index.js").write_text("\n")
    authored = authored_files(tmp_path)
    assert not any("node_modules" in path.parts for path in authored)


def test_pyright_command_uses_shared_guard_and_explicit_node(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    fake_node = tmp_path / "node"
    fake_node.write_text("#!/bin/sh\nexit 0\n")
    fake_node.chmod(0o755)
    monkeypatch.setenv(NODE_EXECUTABLE_ENV, str(fake_node))
    command = pyright_command(
        tmp_path, (tmp_path / "src/a.py", tmp_path / "tests/b.py")
    )
    assert command == (
        sys.executable,
        "-B",
        "-m",
        "devtools.checks.pyright_guard",
        "--worker",
        "--node",
        str(fake_node.resolve()),
        "--node-sha256",
        hashlib.sha256(fake_node.read_bytes()).hexdigest(),
        "--",
        "src/a.py",
        "tests/b.py",
    )
    assert node_executable() == fake_node.resolve()


def test_project_pyright_pin_must_be_unique_and_exact(tmp_path: Path) -> None:
    project = tmp_path / "pyproject.toml"
    project.write_text('[project.optional-dependencies]\ndev=["pyright==1.1.414"]\n')
    assert pinned_pyright_version(tmp_path) == "1.1.414"
    project.write_text('[project.optional-dependencies]\ndev=["pyright>=1"]\n')
    with pytest.raises(ValueError, match="one exact"):
        pinned_pyright_version(tmp_path)
    project.write_text(
        '[project.optional-dependencies]\ndev=["pyright==1.1.414", "pyright==1.1.414"]\n'
    )
    with pytest.raises(ValueError, match="one exact"):
        pinned_pyright_version(tmp_path)


def test_pyright_diagnostic_policy_rejects_any_reported_finding() -> None:
    assert diagnostics_are_clean({"generalDiagnostics": []})
    assert not diagnostics_are_clean(
        {"generalDiagnostics": [{"severity": "information", "message": "found"}]}
    )
    assert not diagnostics_are_clean({"summary": {"errorCount": 0}})


def test_output_capped_pyright_batch_is_never_complete(
    tmp_path: Path,
) -> None:
    log_path = tmp_path / "batch.log"
    diagnostics_path = tmp_path / "batch.diagnostics.json"
    log_path.write_text('{"generalDiagnostics": []}')

    payload, complete, error = capture_batch_diagnostics(
        log_path=log_path,
        diagnostics_path=diagnostics_path,
        process_outcome="output_limit",
    )

    assert PYRIGHT_OUTPUT_LIMIT_BYTES == 32 * 1024**2
    assert payload is None
    assert not complete
    assert error and "retention limit" in error
    assert not diagnostics_path.exists()


def _pyright_payload(
    *,
    version: str = "1.1.414",
    files_analyzed: int = 2,
    errors: int = 0,
    warnings: int = 0,
    information: int = 0,
    diagnostics: list[dict[str, object]] | None = None,
    elapsed: float = 0.25,
) -> dict[str, object]:
    rows = diagnostics or []
    return {
        "version": version,
        "generalDiagnostics": rows,
        "summary": {
            "filesAnalyzed": files_analyzed,
            "errorCount": errors,
            "warningCount": warnings,
            "informationCount": information,
            "timeInSec": elapsed,
        },
    }


def test_pyright_output_requires_complete_root_and_summary_counts() -> None:
    valid = _pyright_payload()
    summary, error = validate_pyright_output(
        valid, expected_version="1.1.414", expected_root_count=2
    )
    assert summary is not None
    assert error is None

    for invalid, roots in (
        (_pyright_payload(files_analyzed=0), 1),
        (_pyright_payload(files_analyzed=1), 2),
        (_pyright_payload(files_analyzed=3), 2),
        (_pyright_payload(version="1.1.413"), 2),
        (_pyright_payload(errors=-1), 2),
        (_pyright_payload(errors=True), 2),
        (_pyright_payload(errors=1), 2),
        (_pyright_payload(warnings=1), 2),
        (_pyright_payload(information=1), 2),
        (_pyright_payload(elapsed=-1), 2),
        (_pyright_payload(elapsed=float("inf")), 2),
        (_pyright_payload(elapsed=float("nan")), 2),
    ):
        summary, error = validate_pyright_output(
            invalid, expected_version="1.1.414", expected_root_count=roots
        )
        assert summary is None
        assert error is not None

    summary, error = validate_pyright_output(
        valid, expected_version="1.1.414", expected_root_count=0
    )
    assert summary is None
    assert error is not None


@pytest.mark.parametrize("severity", ("error", "warning", "information"))
def test_pyright_findings_are_complete_but_not_clean(severity: str) -> None:
    payload = _pyright_payload(
        errors=int(severity == "error"),
        warnings=int(severity == "warning"),
        information=int(severity == "information"),
        diagnostics=[{"severity": severity, "message": "finding"}],
    )
    summary, error = validate_pyright_output(
        payload, expected_version="1.1.414", expected_root_count=2
    )
    assert summary is not None
    assert error is None
    assert not diagnostics_are_clean(payload)


def test_python_toolchain_policy_checks_constraints_target_and_installed_versions(
    tmp_path: Path,
) -> None:
    root = tmp_path
    (root / "devtools/typing").mkdir(parents=True)
    (root / "pyproject.toml").write_text(
        """
[project]
dependencies = ["alpha==1.2.3"]

[project.optional-dependencies]
dev = ["beta==4.5.6"]
profile = ["gamma==7.8.9"]

[build-system]
requires = ["setuptools==80.0.0"]
""",
        encoding="utf-8",
    )
    (root / "devtools/typing/constraints-py314-macos.txt").write_text(
        """
# Target: CPython 3.14.8 / macOS arm64
alpha==1.2.3
beta==4.5.6
gamma==7.8.9
setuptools==80.0.0
transitive==2.3.4
""",
        encoding="utf-8",
    )
    installed = {
        "alpha": "1.2.3",
        "beta": "4.5.6",
        "gamma": "7.8.9",
        "setuptools": "80.0.0",
        "transitive": "2.3.4",
    }

    for version in ("3.14.0", "3.14.8", "3.14.11", "3.14.99"):
        assert (
            python_toolchain_violations(
                root,
                version_reader=installed.__getitem__,
                python_version=version,
                implementation="CPython",
                system="Darwin",
                machine="arm64",
            )
            == ()
        )

    for version in ("3.13.0", "3.15.0", "3.14.0rc1", "3.14"):
        assert any(
            "exactly one target" in violation
            for violation in python_toolchain_violations(
                root,
                version_reader=installed.__getitem__,
                python_version=version,
                implementation="CPython",
                system="Darwin",
                machine="arm64",
            )
        )

    for implementation, system, machine in (
        ("PyPy", "Darwin", "arm64"),
        ("CPython", "Darwin", "x86_64"),
        ("CPython", "Linux", "aarch64"),
    ):
        assert any(
            "exactly one target" in violation
            for violation in python_toolchain_violations(
                root,
                version_reader=installed.__getitem__,
                python_version="3.14.11",
                implementation=implementation,
                system=system,
                machine=machine,
            )
        )

    installed["beta"] = "4.5.7"
    violations = python_toolchain_violations(
        root,
        version_reader=installed.__getitem__,
        python_version="3.14.8",
        implementation="CPython",
        system="Darwin",
        machine="arm64",
    )
    assert any("beta version 4.5.7" in violation for violation in violations)
    assert any(
        "runtime" in violation
        for violation in python_toolchain_violations(
            root,
            version_reader=installed.__getitem__,
            python_version="3.13.0",
            implementation="CPython",
            system="Darwin",
            machine="arm64",
        )
    )

    # A new minor requires its own declared and independently checked lock.
    py315 = root / "devtools/typing/constraints-py315-macos.txt"
    py315.write_text(
        (root / "devtools/typing/constraints-py314-macos.txt")
        .read_text(encoding="utf-8")
        .replace("3.14.8", "3.15.1"),
        encoding="utf-8",
    )
    installed["beta"] = "4.5.6"
    assert not python_toolchain_violations(
        root,
        version_reader=installed.__getitem__,
        python_version="3.15.2",
        implementation="CPython",
        system="Darwin",
        machine="arm64",
    )

    linux_lock = root / "devtools/typing/constraints-py314-linux.txt"
    linux_lock.write_text(
        (root / "devtools/typing/constraints-py314-macos.txt")
        .read_text(encoding="utf-8")
        .replace("macOS arm64", "Linux aarch64"),
        encoding="utf-8",
    )
    installed["beta"] = "4.5.6"
    assert (
        python_toolchain_violations(
            root,
            version_reader=installed.__getitem__,
            python_version="3.14.8",
            implementation="CPython",
            system="Linux",
            machine="arm64",
        )
        == ()
    )
    (root / "devtools/typing/constraints-duplicate.txt").write_text(
        linux_lock.read_text(encoding="utf-8").replace("3.14.8", "3.14.11"),
        encoding="utf-8",
    )
    assert any(
        "exactly one target" in violation
        for violation in python_toolchain_violations(
            root,
            version_reader=installed.__getitem__,
            python_version="3.14.8",
            implementation="CPython",
            system="Linux",
            machine="aarch64",
        )
    )


def test_toolchain_platform_aliases_and_invalid_inputs(tmp_path: Path) -> None:
    from devtools.checks.host_platform import host_platform

    (tmp_path / "devtools/typing").mkdir(parents=True)
    (tmp_path / "pyproject.toml").write_text(
        '[project]\n[project.optional-dependencies]\ndev = ["tool==1"]\n'
        '[build-system]\nrequires = ["tool==1"]\n',
        encoding="utf-8",
    )
    locks = tmp_path / "devtools/typing"
    (locks / "linux.txt").write_text(
        "# Target: CPython 3.14.11 / Linux x86_64\ntool==1\n",
        encoding="utf-8",
    )
    (locks / "mac.txt").write_text(
        "# Target: CPython 3.14.11 / macOS arm64\ntool==1\n",
        encoding="utf-8",
    )
    # Only constraints-*.txt are admitted by the lock inventory.
    (locks / "linux.txt").rename(locks / "constraints-linux.txt")
    (locks / "mac.txt").rename(locks / "constraints-mac.txt")

    def check(system: str, machine: str) -> tuple[str, ...]:
        return python_toolchain_violations(
            tmp_path,
            version_reader=lambda _name: "1",
            python_version="3.14.11",
            implementation="CPython",
            system=system,
            machine=machine,
        )

    for system, machine in (
        ("LINUX", "AMD64"),
        ("linux", "x86_64"),
        ("Darwin", "aarch64"),
        ("MACOS", "ARM64"),
    ):
        assert check(system, machine) == ()
    for system, machine in (
        ("", "arm64"),
        ("Darwin", ""),
        ("other", "arm64"),
        ("Linux", "riscv64"),
    ):
        assert any("exactly one target" in error for error in check(system, machine))
    assert (
        host_platform("Darwin", "aarch64").manifest()
        == host_platform("macOS", "arm64").manifest()
    )
    (locks / "constraints-unknown.txt").write_text(
        "# Target: CPython 3.14.11 / other arm64\ntool==1\n", encoding="utf-8"
    )
    assert any("exactly one target" in error for error in check("other", "arm64"))
    for version, implementation in (("", "CPython"), ("3.14.11", "")):
        assert any(
            "exactly one target" in error
            for error in python_toolchain_violations(
                tmp_path,
                version_reader=lambda _name: "1",
                python_version=version,
                implementation=implementation,
                system="Darwin",
                machine="arm64",
            )
        )
    (locks / "constraints-duplicate.txt").write_text(
        "# Target: CPython 3.14.9 / linux AMD64\ntool==1\n", encoding="utf-8"
    )
    assert any("found 2" in error for error in check("Linux", "x86_64"))


def test_shared_toolchain_settings_are_strict_and_pinned() -> None:
    root = Path(__file__).resolve().parents[2]
    raw_config = tomllib.loads((root / "pyproject.toml").read_text(encoding="utf-8"))
    config = string_keyed_mapping(raw_config)
    assert config is not None
    project = string_keyed_mapping(config.get("project"))
    assert project is not None
    tool = string_keyed_mapping(config.get("tool"))
    assert tool is not None
    assert not {"pyright", "mypy", "ruff"}.intersection(tool)
    with shared_quality_configs(root) as (style, types, project_config):
        pyright = string_keyed_mapping(json.loads(project_config.read_bytes()))
        ruff_lint = string_keyed_mapping(tomllib.loads(style.read_text()).get("lint"))
        assert "strict = True" in types.read_text()
    assert pyright is not None and pyright["typeCheckingMode"] == "strict"
    assert pyright["pythonVersion"] == "3.11"
    assert "venvPath" not in pyright and "venv" not in pyright
    assert {p.relative_to(root).parts[0] for p in pyright_sources(root)} == {
        "src",
        "tests",
        "devtools",
    }
    assert ruff_lint is not None
    assert ruff_lint.get("select") == ["E4", "E7", "E9", "F"]
    assert ruff_lint.get("extend-select") == ["I", "UP", "B", "ANN", "RUF100", "TC004"]
    assert ruff_lint.get("preview", False) is False
    optional = string_keyed_mapping(project.get("optional-dependencies"))
    assert optional is not None
    dev = optional.get("dev")
    assert isinstance(dev, list)
    assert "pyright==1.1.414" in dev and "nodeenv==1.12.0" in dev
