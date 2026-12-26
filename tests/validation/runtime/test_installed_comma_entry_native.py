"""Exercise installed Comma native tiles and exact compact addresses."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.host_platform import host_platform
from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import (
    console_command,
    fixture_command,
    installed_interpreter,
    module_command,
)
from tests.validation.runtime.comma_decimal_source_cases import CASES, cartier_case

pytestmark = pytest.mark.validation


def _environment() -> dict[str, str]:
    return {**installed_environment(), "NUMBER_COMPILER_ENABLE_NATIVE_COMMA": "1"}


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_decimal_tile_backend(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    interpreter = installed_interpreter(mode)
    backend = (
        {"x86_64": "sse2", "arm64": "neon"}.get(host_platform().machine, "portable")
        if mode == "native"
        else "absent"
    )
    mixed_index, mixed_value = cartier_case()
    index, coefficient, exponent, correction = CASES[0]
    collar = coefficient * 10**exponent + correction
    subprocess.run(
        fixture_command(
            interpreter,
            Path(__file__).with_name("comma_native_decimal_fixture.py"),
            backend,
        ),
        input=json.dumps(
            {
                "mixed": [str(mixed_index), str(mixed_value)],
                "collar": [str(index), str(collar)],
            }
        ),
        cwd=tmp_path,
        env=_environment(),
        capture_output=True,
        text=True,
        timeout=35,
        check=True,
    )


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_astronomical_address_never_expands(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    interpreter = installed_interpreter(mode)
    wraps = 10**100
    exponent = 929 + 924 * wraps
    scale = exponent - 40
    address = f"{wraps},7,{scale},-41"
    placements = (
        (0, (-1858) % 10**16),
        (1 << 200, 10**16 - 1),
        (scale - 7, 322 * 10**7 - 1),
        (scale + 4, 0),
        (exponent - 5, 10**5),
        (exponent + 1, 0),
    )
    for entry, (start, expected) in zip(
        (console_command, module_command) * 3, placements, strict=True
    ):
        completed = subprocess.run(
            entry(
                interpreter,
                "comma",
                "--entry-cut",
                address,
                "--entry-band",
                f"{start},16",
                "--info",
                "metrics",
                "--format",
                "json",
            ),
            cwd=tmp_path,
            env=_environment(),
            capture_output=True,
            text=True,
            timeout=20,
            check=True,
        )
        packet = json.loads(completed.stdout)
        assert packet["index"]["wraps"] == wraps
        assert packet["value"] is None
        result = packet["info"]["spatial.decimal-band"]
        assert result["digits"] == [int(d) for d in f"{expected:016d}"[::-1]]
        counters = packet["info"]["metrics"]["execution_metrics"]["comma"]
        assert counters["source_entry_receipt_admissions"] == 1
        assert counters["source_entry_receipt_read_bytes"] == 379
        assert counters["index_round_decodes"] == 1
        assert counters["decimal_entry_band_builds"] == 1
        assert counters["decimal_entry_band_reads"] == 1
        assert counters.get("writer_completions", 0) == 0
        assert "decimal_native_tile_builds" not in counters


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_later_entry_guard_and_decimal_cli(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    interpreter = installed_interpreter(mode)
    for address, expected in (
        ("1,7,900,-41", str(10**1853 + 322 * 10**900 - 1858)),
        ("1,1,1853,0", None),
    ):
        completed = subprocess.run(
            module_command(
                interpreter,
                "comma",
                "--entry-cut",
                address,
                "--max-output-bits",
                "7000",
                "--format",
                "json",
            ),
            cwd=tmp_path,
            env=_environment(),
            capture_output=True,
            text=True,
            timeout=20,
        )
        packet = json.loads(completed.stdout)
        assert packet["value"] == expected
        if expected is None:
            assert completed.returncode == 3
            assert packet["info"]["safety.certificate"]["status"] == "unknown"
        else:
            assert completed.returncode == 0
