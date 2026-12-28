"""The NC adapter uses the pinned shared runtime without version overrides."""

import importlib.metadata
import os
import sys
from pathlib import Path
from typing import NoReturn

import pytest

from devtools.checks import pyright_guard
from devtools.checks.pyright_policy import node_digest
from verified_tooling.quality import presets, pyright_runtime


def test_guard_executes_one_shared_bounded_batch_with_clean_environment(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    node = tmp_path / "node"
    node.write_text("node")
    script = tmp_path / "index.js"
    script.write_text("js")
    (tmp_path / "pyproject.toml").write_text("")
    (tmp_path / "a.py").write_text("x = 1\n")
    monkeypatch.chdir(tmp_path)
    monkeypatch.setattr(
        pyright_runtime, "resolve", lambda: pyright_runtime.Runtime(node, script)
    )

    def entrypoint(_root: Path) -> Path:
        return script

    def version(_name: str) -> str:
        return "1.12.0"

    monkeypatch.setattr(pyright_guard, "pyright_entrypoint", entrypoint)

    def fingerprint(_path: Path) -> str:
        return pyright_guard.BUNDLED_SHA256

    monkeypatch.setattr(pyright_guard, "bundled_digest", fingerprint)
    monkeypatch.setattr(importlib.metadata, "version", version)
    monkeypatch.setenv("NODE_OPTIONS", "--require=untrusted")
    monkeypatch.setenv("PYRIGHT_PYTHON_USE_BUNDLED_PYRIGHT", "0")
    monkeypatch.setattr(
        sys,
        "argv",
        [
            "pyright_guard",
            "--node",
            str(node),
            "--node-sha256",
            node_digest(node),
            "--",
            "a.py",
        ],
    )
    seen: list[tuple[str, tuple[str, ...], dict[str, str]]] = []

    class Executed(Exception):
        pass

    def execute(path: str, args: tuple[str, ...], env: dict[str, str]) -> NoReturn:
        seen.append((path, args, env))
        raise Executed

    monkeypatch.setattr(os, "execve", execute)
    (tmp_path / presets.MANIFEST).write_text("version = 1\n")
    with pytest.raises(ValueError, match="parent-owned"):
        pyright_guard.main()
    with presets.configured(tmp_path) as configs:
        sys.argv[-2:-2] = ["--config", str(configs[2])]
        with pytest.raises(Executed):
            pyright_guard.main()
        assert str(configs[2].resolve()) in seen[0][1]
        configs[2].write_text("{}")
        with pytest.raises(ValueError, match="differs"):
            pyright_guard.main()
    assert len(seen) == 1
    assert seen[0][0] == str(node)
    assert "--max-old-space-size=2048" in seen[0][1]
    assert "--outputjson" in seen[0][1]
    assert "NODE_OPTIONS" not in seen[0][2]
    assert "PYRIGHT_PYTHON_USE_BUNDLED_PYRIGHT" not in seen[0][2]


@pytest.mark.parametrize(
    "key",
    [
        "PYRIGHT_PYTHON_FORCE_VERSION",
        "PYRIGHT_PYTHON_PYLANCE_VERSION",
        "PYRIGHT_PYTHON_NODE_VERSION",
    ],
)
def test_guard_rejects_version_overrides(
    key: str, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv(key, "latest")
    monkeypatch.setattr(
        sys, "argv", ["pyright_guard", "--node", str(tmp_path / "node"), "--verify"]
    )
    with pytest.raises(ValueError, match="version override"):
        pyright_guard.main()


def test_bundle_fingerprint_rejects_mutation_and_symlink(tmp_path: Path) -> None:
    entry = tmp_path / "index.js"
    entry.write_text("one")
    original = pyright_guard.bundled_digest(tmp_path)
    entry.write_text("two")
    assert pyright_guard.bundled_digest(tmp_path) != original
    entry.unlink()
    entry.symlink_to(tmp_path / "elsewhere")
    with pytest.raises(ValueError, match="symlink"):
        pyright_guard.bundled_digest(tmp_path)


def test_runtime_receipt_requires_exact_identity_and_untampered_log(
    tmp_path: Path,
) -> None:
    import hashlib
    import json

    from devtools.checks.test_run_evidence import validate_pyright_runtime

    path = tmp_path / "pyright-bundled-verify.log"
    value = {
        "pyright": pyright_runtime.PYRIGHT,
        "bundle_sha256": pyright_guard.BUNDLED_SHA256,
        "node": pyright_runtime.NODE,
        "node_sha256": "a" * 64,
    }
    path.write_text(json.dumps(value))
    step: dict[str, object] = {
        "promoted_log_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "process_outcome": "completed",
        "cleanup_confirmed": True,
        "log_complete": True,
    }
    validate_pyright_runtime(step, tmp_path)
    value["node"] = "0.0.0"
    path.write_text(json.dumps(value))
    step["promoted_log_sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
    with pytest.raises(ValueError, match="identity or receipt hash"):
        validate_pyright_runtime(step, tmp_path)
    value["node"] = pyright_runtime.NODE
    path.write_text(json.dumps(value))
    step["promoted_log_sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
    step["cleanup_confirmed"] = False
    with pytest.raises(ValueError, match="identity or receipt hash"):
        validate_pyright_runtime(step, tmp_path)
    step["cleanup_confirmed"] = True
    path.write_text(json.dumps(value) + " ")
    with pytest.raises(ValueError, match="identity or receipt hash"):
        validate_pyright_runtime(step, tmp_path)


def test_guard_refuses_duplicate_hidden_and_foreign_sources(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    node = tmp_path / "node"
    node.write_text("node")
    script = tmp_path / "index.js"
    script.write_text("js")
    normal = tmp_path / "normal.py"
    normal.write_text("x = 1\n")
    hidden = tmp_path / ".hidden" / "test.py"
    hidden.parent.mkdir()
    hidden.write_text("x = 1\n")
    foreign = tmp_path.parent / (tmp_path.name + "-foreign.py")
    foreign.write_text("x = 1\n")
    monkeypatch.chdir(tmp_path)
    monkeypatch.setattr(
        pyright_runtime, "resolve", lambda: pyright_runtime.Runtime(node, script)
    )

    def entrypoint(_root: Path) -> Path:
        return script

    def version(_name: str) -> str:
        return "1.12.0"

    def fingerprint(_path: Path) -> str:
        return pyright_guard.BUNDLED_SHA256

    monkeypatch.setattr(pyright_guard, "pyright_entrypoint", entrypoint)
    monkeypatch.setattr(importlib.metadata, "version", version)
    monkeypatch.setattr(pyright_guard, "bundled_digest", fingerprint)
    for files in (("normal.py", "normal.py"), (".hidden/test.py",), (str(foreign),)):
        monkeypatch.setattr(
            sys,
            "argv",
            [
                "pyright_guard",
                "--node",
                str(node),
                "--node-sha256",
                node_digest(node),
                "--",
                *files,
            ],
        )
        with pytest.raises(ValueError, match="invalid, hidden, duplicate or foreign"):
            pyright_guard.main()
    original = node_digest(node)
    node.write_text("replaced executable")
    monkeypatch.setattr(
        sys,
        "argv",
        [
            "pyright_guard",
            "--node",
            str(node),
            "--node-sha256",
            original,
            "--",
            "normal.py",
        ],
    )
    with pytest.raises(ValueError, match="Node bytes differ"):
        pyright_guard.main()
