"""Installed launches ignore checkout import paths and preserve case settings."""

import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import (
    console_command,
    fixture_command,
    installed_interpreter,
    module_command,
)


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_poisoned_python_environment_cannot_replace_installed_package(
    mode: Literal["native", "pure"], tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    interpreter = installed_interpreter(mode)
    poisoned = tmp_path / "poison"
    (poisoned / "number_compiler").mkdir(parents=True)
    (poisoned / "number_compiler" / "__init__.py").write_text(
        'raise RuntimeError("poisoned checkout imported")\n'
    )
    monkeypatch.setenv("PYTHONPATH", str(poisoned))
    monkeypatch.setenv("PYTHONHOME", str(poisoned))
    monkeypatch.setenv("MYPYPATH", str(poisoned))
    monkeypatch.setenv("NUMBER_COMPILER_TEST_FEATURE", "preserved")
    env = installed_environment()
    assert env["NUMBER_COMPILER_TEST_FEATURE"] == "preserved"
    assert not {"PYTHONPATH", "PYTHONHOME", "MYPYPATH"} & env.keys()
    for command in (
        console_command(interpreter, "prime", "--nth", "0"),
        module_command(interpreter, "prime", "--nth", "0"),
    ):
        run = subprocess.run(
            command, env=env, cwd=tmp_path, capture_output=True, text=True, check=True
        )
        assert run.stdout.strip() == "2"

    fixture = tmp_path / "check_installed.py"
    fixture.write_text(
        "from importlib.metadata import distribution\n"
        "from pathlib import Path\n"
        "import number_compiler\n"
        "dist = distribution('number-compiler')\n"
        "owned = {Path(dist.locate_file(p)).resolve() for p in dist.files}\n"
        "assert Path(number_compiler.__file__).resolve() in owned\n"
    )
    subprocess.run(
        fixture_command(interpreter, fixture),
        env=env,
        cwd=tmp_path,
        capture_output=True,
        text=True,
        check=True,
    )
