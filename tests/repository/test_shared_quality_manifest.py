"""Shared quality presets retain their owner and reject local policy copies."""

import subprocess
from pathlib import Path

import pytest

from devtools.checks.toolchain_policy import shared_quality_configs


def _track(root: Path) -> None:
    for command in (("init", "-q"), ("add", "--", ".")):
        subprocess.run(("git", *command), cwd=root, check=True, timeout=10)


def _source(root: Path) -> None:
    (root / "src").mkdir()
    (root / "pyproject.toml").write_text("[project]\nname = 'example'\n")
    (root / "verified-quality.toml").write_text(
        'version = 1\npython_version = "3.11"\nimport_roots = ["src"]\n'
        'extend_select = ["I", "UP", "B", "ANN", "RUF100", "TC004"]\n'
    )


@pytest.mark.parametrize("name", (".clang-format", ".clang-tidy", ".clangd"))
def test_guard_keeps_native_policy_blocking(tmp_path: Path, name: str) -> None:
    _source(tmp_path)
    (tmp_path / name).write_text("native")
    _track(tmp_path)
    with pytest.raises(ValueError, match=name):
        with shared_quality_configs(tmp_path):
            pytest.fail("local native policies must block adoption")


def test_parent_owns_config_lifetime(tmp_path: Path) -> None:
    _source(tmp_path)
    _track(tmp_path)
    with shared_quality_configs(tmp_path) as configs:
        assert all(path.is_file() for path in configs)
        assert 'target-version = "py311"' in configs[0].read_text()
        assert "TC004" in configs[0].read_text()
        assert "python_version = 3.11" in configs[1].read_text()
        assert '"pythonVersion": "3.11"' in configs[2].read_text()
    assert all(not path.exists() for path in configs)
