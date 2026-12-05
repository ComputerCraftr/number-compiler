"""Independent decimal source-cycle controls through fresh installed wheels."""

from __future__ import annotations

import json
import subprocess
from collections.abc import Callable
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list,
    string_keyed_mapping,
)
from tests.support.installed_wheel_fixture import (
    console_command,
    fixture_command,
    installed_interpreter,
    module_command,
)
from tests.validation.runtime.comma_decimal_source_cases import (
    CASES,
    cartier_case,
    repeated_motif_case,
)

pytestmark = pytest.mark.validation


def collar_cases() -> tuple[tuple[int, int], ...]:
    return tuple(
        (index, coefficient * 10**exponent + correction)
        for index, coefficient, exponent, correction in CASES
    )


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_comma_decimal_cuts(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    interpreter = installed_interpreter(mode)
    collars = collar_cases()
    mixed = (
        repeated_motif_case("99991"),
        repeated_motif_case("987654"),
        cartier_case(),
    )
    fixture = Path(__file__).with_name("comma_decimal_readout_fixture.py")
    data = {
        "collars": [(str(index), str(value)) for index, value in collars],
        "mixed": [(str(index), str(value)) for index, value in mixed],
    }
    result = subprocess.run(
        fixture_command(interpreter, fixture),
        input=json.dumps(data),
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        timeout=55,
        check=True,
    )
    reports = json.loads(result.stdout)
    assert is_object_list(reports) and len(reports) == 6
    for item in reports:
        report = string_keyed_mapping(item)
        assert report is not None
        assert report.get("comma_writer_completions", 0) == 0


@pytest.mark.parametrize("mode", ("native", "pure"))
@pytest.mark.parametrize("entry", (console_command, module_command))
def test_installed_comma_decimal_render(
    mode: Literal["native", "pure"],
    entry: Callable[..., list[str]],
    tmp_path: Path,
) -> None:
    interpreter = installed_interpreter(mode)
    assert callable(entry)
    for index, value in (collar_cases()[0], collar_cases()[1], collar_cases()[3]):
        result = subprocess.run(
            entry(
                interpreter,
                "comma",
                "--nth",
                str(index),
                "--max-output-bits",
                "4096",
                "--format",
                "json",
                "--info",
                "metrics",
            ),
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            timeout=20,
            check=True,
        )
        packet = json.loads(result.stdout)
        assert packet["value"] == str(value)
        assert packet["output_base"] == 10
        assert packet["info"]["metrics"]["schema_version"] == 9
        work = packet["info"]["metrics"]["execution_metrics"]["comma"]
        assert work["decimal_admissions"] > 0
        assert work.get("writer_completions", 0) == 0
    index, value = collar_cases()[1]
    other_base = subprocess.run(
        entry(
            interpreter,
            "comma",
            "--nth",
            str(index),
            "--output-base",
            "16",
            "--max-output-bits",
            "4096",
            "--format",
            "json",
        ),
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        timeout=20,
        check=True,
    )
    assert json.loads(other_base.stdout)["value"] == format(value, "x")
    limited = subprocess.run(
        entry(interpreter, "comma", "--nth", str(index), "--max-output-bits", "16"),
        cwd=tmp_path,
        env=installed_environment(),
        capture_output=True,
        text=True,
        timeout=20,
        check=False,
    )
    assert limited.returncode != 0
    assert "max-output-bits" in limited.stderr
