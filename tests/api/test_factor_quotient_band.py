"""Live factor evidence supplies its own bounded raw predecessor view."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from number_compiler.api.cli import main
from number_compiler.sequences.power_numbers.predecessor_tiles import (
    PredecessorTileReader,
)
from tests.sequences.power_numbers.support.predecessor import literal_predecessor
from tests.support.installed_wheel_fixture import (
    console_command,
    installed_interpreter,
    module_command,
)


def test_only_an_explicit_factor_band_opens_the_source(
    capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    def forbidden(*_args: object, **_kwargs: object) -> None:
        pytest.fail("factor arithmetic opened the spatial source")

    monkeypatch.setattr(PredecessorTileReader, "__init__", forbidden)
    args = ["mersenne", "--nth", "223", "--no-value", "--format", "json"]
    assert main([*args, "--info", "number-theory.factor"]) == 0
    row = json.loads(capsys.readouterr().out)["info"]["number-theory.factor"]
    assert row["factor_witness"] == 18287 and "quotient_band" not in row
    assert (
        main(
            [*args, "--info", "number-theory.factor", "--factor-quotient-band", "0,65"]
        )
        == 2
    )
    assert "quotient band length" in capsys.readouterr().err
    assert (
        main(
            [
                *args,
                "--info",
                "number-theory.factor",
                "--factor-quotient-band",
                "0,8",
                "--max-output-bits",
                "7",
            ]
        )
        == 2
    )
    assert "factor quotient band exceeds" in capsys.readouterr().err


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_factor_band_uses_the_real_source_seam(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    interpreter = installed_interpreter(mode)
    env = installed_environment()
    env["NUMBER_COMPILER_ENABLE_NATIVE_POWER_QUOTIENT"] = "1"
    cases = (
        (console_command, "mersenne", "223", "112,32", 18287),
        (module_command, "fermat", "5", "0,4", 641),
    )
    for entry, family, index, band, factor in cases:
        output = subprocess.run(
            entry(
                interpreter,
                family,
                "--nth",
                index,
                "--no-value",
                "--format",
                "json",
                "--info",
                "number-theory.factor",
                "--factor-quotient-band",
                band,
            ),
            cwd=tmp_path,
            env=env,
            check=True,
            text=True,
            capture_output=True,
            timeout=15,
        )
        row = json.loads(output.stdout)["info"]["number-theory.factor"]
        assert row["factor_witness"] == factor
        view = row["quotient_band"]
        assert view["status"] == "available"
        assert view["coordinate"] == "raw-predecessor-lsd-first"
        word = literal_predecessor(
            view["source_degree"],
            view["source_shift"],
            view["source_level"],
        )
        assert view["packed_bits"] == (word >> view["start"]) & (
            (1 << view["count"]) - 1
        )
        if family == "mersenne" and mode == "native":
            assert view["work"]["fermat_predecessor_native_calls"] == 1
            assert "fermat_predecessor_tile_builds" not in view["work"]
        else:
            assert "fermat_predecessor_native_calls" not in view["work"]
