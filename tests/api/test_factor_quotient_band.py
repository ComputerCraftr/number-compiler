"""Live factor evidence supplies its own bounded raw predecessor view."""

from __future__ import annotations

import json
import platform
import subprocess
import sys
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from number_compiler.api.cli import main
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.power_numbers.predecessor_source import PredecessorSource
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
    refusal = json.loads(capsys.readouterr().out)
    assert refusal["status"] == "budget_exhausted"
    assert "factor quotient band exceeds" in refusal["error"]["message"]


def test_multiple_factor_bands_reuse_a_single_source_and_revoke_on_close(
    capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    readers: list[PredecessorTileReader] = []
    original = PredecessorTileReader.__init__

    def record(
        reader: PredecessorTileReader, source: PredecessorSource, ledger: ResourceLedger
    ) -> None:
        original(reader, source, ledger)
        readers.append(reader)

    monkeypatch.setattr(PredecessorTileReader, "__init__", record)
    args = [
        "mersenne",
        "--nth",
        "223",
        "--no-value",
        "--format",
        "json",
        "--info",
        "number-theory.factor",
        "--factor-quotient-band",
        "96,32,128,16,111,32",
    ]
    assert main(args) == 0
    row = json.loads(capsys.readouterr().out)["info"]["number-theory.factor"]
    bands = row["quotient_bands"]
    assert row["factor_witness"] == 18287 and len(readers) == 1
    word = literal_predecessor(5, 4, 5)
    for view in bands:
        assert view["packed_bits"] == (word >> view["start"]) & (
            (1 << view["count"]) - 1
        )
    assert bands[-1]["work"]["fermat_predecessor_tile_hits"] == 2
    assert "fermat_predecessor_tile_builds" not in bands[-1]["work"]
    assert "fermat_predecessor_native_calls" not in bands[-1]["work"]
    with pytest.raises(ValueError, match="closed"):
        readers[0].read_band(111, 32)
    assert main([*args, "--max-output-bits", "79"]) == 2
    refusal = json.loads(capsys.readouterr().out)
    assert refusal["status"] == "budget_exhausted"
    assert "factor quotient band exceeds" in refusal["error"]["message"]

    assert main(args[:-1] + ["0,96,32,155,2,128,16"]) == 0
    selected = json.loads(capsys.readouterr().out)["info"]["number-theory.factor"]
    assert [view["status"] for view in selected["quotient_bands"]] == [
        "available",
        "unavailable",
        "available",
    ]
    assert all(
        view.get("source_component", 0) == 0 for view in selected["quotient_bands"]
    )
    assert main(args[:-1] + ["1,96,32,128,16"]) == 2
    assert "component was not issued" in capsys.readouterr().err

    # The first source tile starts at an unaligned coordinate. Its phase,
    # rather than an assumed physical alignment, authenticates the second cut.
    assert main(args[:-1] + ["5,64,15,32"]) == 0
    views = json.loads(capsys.readouterr().out)["info"]["number-theory.factor"][
        "quotient_bands"
    ]
    assert views[1]["packed_bits"] == (word >> 15) & ((1 << 32) - 1)
    assert views[1]["work"]["fermat_predecessor_tile_hits"] == 1
    assert "fermat_predecessor_tile_builds" not in views[1]["work"]
    assert "fermat_predecessor_native_calls" not in views[1]["work"]


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_factor_band_uses_the_real_source_seam(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    interpreter = installed_interpreter(mode)
    env = installed_environment()
    cases = (
        (console_command, "mersenne", "223", "112,32", 18287),
        (module_command, "fermat", "5", "0,4", 641),
    )
    for entry, family, index, band, factor in cases:
        for setting in (None, "0", "1"):
            if setting is None:
                env.pop("NUMBER_COMPILER_ENABLE_NATIVE_POWER_QUOTIENT", None)
            else:
                env["NUMBER_COMPILER_ENABLE_NATIVE_POWER_QUOTIENT"] = setting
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
            default_supported = (
                sys.platform == "darwin"
                and platform.machine().lower() in ("arm64", "aarch64")
            )
            if (
                family == "mersenne"
                and mode == "native"
                and (setting == "1" or (setting is None and default_supported))
            ):
                assert view["work"]["fermat_predecessor_native_calls"] == 1
                assert "fermat_predecessor_tile_builds" not in view["work"]
            else:
                assert "fermat_predecessor_native_calls" not in view["work"]


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_multiple_factor_bands_reuse_the_source(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    interpreter = installed_interpreter(mode)
    env = installed_environment()
    env["NUMBER_COMPILER_ENABLE_NATIVE_POWER_QUOTIENT"] = "1"
    for entry in (console_command, module_command):
        output = subprocess.run(
            entry(
                interpreter,
                "mersenne",
                "--nth",
                "223",
                "--no-value",
                "--format",
                "json",
                "--info",
                "number-theory.factor",
                "--factor-quotient-band",
                "96,32,128,16,111,32",
            ),
            cwd=tmp_path,
            env=env,
            check=True,
            text=True,
            capture_output=True,
            timeout=15,
        )
        row = json.loads(output.stdout)["info"]["number-theory.factor"]
        word = literal_predecessor(5, 4, 5)
        assert row["factor_witness"] == 18287
        for view in row["quotient_bands"]:
            assert view["packed_bits"] == (word >> view["start"]) & (
                (1 << view["count"]) - 1
            )
        final = row["quotient_bands"][-1]["work"]
        assert final["fermat_predecessor_tile_hits"] == 2
        assert "fermat_predecessor_tile_builds" not in final
        assert "fermat_predecessor_native_calls" not in final
