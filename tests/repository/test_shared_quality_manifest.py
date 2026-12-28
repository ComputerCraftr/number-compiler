"""Shared quality presets retain their owner and reject local policy copies."""

import hashlib
import subprocess
from pathlib import Path

import pytest

from devtools.checks.toolchain_policy import shared_quality_configs


def _source(root: Path) -> None:
    (root / "src").mkdir()
    (root / "pyproject.toml").write_text("[project]\nname = 'example'\n")
    (root / "verified-quality.toml").write_text(
        'version = 1\npython_version = "3.11"\nimport_roots = ["src"]\n'
        'extend_select = ["I", "UP", "B", "ANN", "RUF100", "TC004"]\n'
    )


def test_guard_keeps_native_policy_blocking(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    _source(tmp_path)
    monkeypatch.setattr(
        subprocess,
        "check_output",
        lambda *args, **kwargs: b".clang-format\0.clang-tidy\0",
    )
    with pytest.raises(ValueError, match=".clang-format"):
        with shared_quality_configs(tmp_path):
            pytest.fail("local native policies must block adoption")


def test_parent_owns_config_lifetime(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    _source(tmp_path)
    names = (".clang-format", ".clang-tidy", ".clangd")
    for name in names:
        (tmp_path / name).write_text(name)
    manifest = tmp_path / "verified-quality.toml"
    with manifest.open("a") as out:
        out.write(
            '\n[pending_native]\nowner = "test"\nreason = "test"\nexpires = "2099-01-01"\n[pending_native.files]\n'
        )
        for name in names:
            digest = hashlib.sha256((tmp_path / name).read_bytes()).hexdigest()
            out.write(f'"{name}" = "{digest}"\n')
    monkeypatch.setattr(
        subprocess,
        "check_output",
        lambda *args, **kwargs: (
            b"pyproject.toml\0.clang-format\0.clang-tidy\0.clangd\0"
        ),
    )
    with shared_quality_configs(tmp_path) as configs:
        assert all(path.is_file() for path in configs)
        assert 'target-version = "py311"' in configs[0].read_text()
        assert "TC004" in configs[0].read_text()
        assert "python_version = 3.11" in configs[1].read_text()
        assert '"pythonVersion": "3.11"' in configs[2].read_text()
    assert all(not path.exists() for path in configs)
    (tmp_path / ".clang-tidy").write_text("tampered")
    with pytest.raises(ValueError, match="pending native preset drift"):
        with shared_quality_configs(tmp_path):
            pytest.fail("changed native policy must be rejected")
