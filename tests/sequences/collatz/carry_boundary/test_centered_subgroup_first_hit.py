"""Bounded carry first hits over the source's reduced unit subgroup."""

from __future__ import annotations

import json
import os
import subprocess
from pathlib import Path
from random import Random

import pytest

from devtools.checks.installed_environment import installed_environment
from number_compiler.api.cli import main
from number_compiler.arithmetic.fields.dyadic_unit_phase import DyadicUnitPhase
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.collatz.carry_boundary import centered_carry_future
from number_compiler.sequences.collatz.carry_boundary.future_carry_bellman import (
    centered_carry_signal,
)
from tests.sequences.collatz.carry_boundary.installed_centered_subgroup_fixture import (
    check_high_cut,
)


def _literal(
    source: int, cuts: tuple[int, ...], horizon: int, corrected: bool
) -> int | None:
    for tick in range(1, horizon + 1):
        if all(
            (
                (
                    pow(base, tick) * ((source + 1) % (1 << cut))
                    + ((-(1 << tick)) % (1 << cut) if corrected and base == 3 else 0)
                )
                >> cut
            )
            % 2
            == 0
            for base in (3, 5, 15)
            for cut in cuts
        ):
            return tick
    return None


def test_dense_closed_first_hit_does_not_construct_a_phase_walk(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden(*_args: object, **_kwargs: object) -> None:
        pytest.fail("closed carry subgroup reconstructed phase rows")

    monkeypatch.setattr(centered_carry_future, "_even_carry_row", forbidden)
    monkeypatch.setattr(DyadicUnitPhase, "from_exponent", forbidden)
    check_high_cut()


def test_sparse_residual_and_correction_match_literal_first_hits() -> None:
    rng = Random(2811)
    for _ in range(250):
        valuation = rng.randrange(2, 150)
        source = ((rng.getrandbits(12) | 1) << valuation) - 1
        prefix = rng.randrange(1, 6)
        cuts = tuple(
            [valuation + i for i in range(1, prefix + 1)]
            + [valuation + rng.randrange(prefix + 2, prefix + 7), 0, valuation]
        )
        horizon = rng.randrange(valuation + 1)
        ledger = ResourceLedger()
        result = centered_carry_signal(source, cuts, horizon=horizon, ledger=ledger)
        assert result.hits.homogeneous == _literal(source, cuts, horizon, False)
        assert result.hits.corrected == _literal(source, cuts, horizon, True)
        assert ledger.nodes == ledger.entries == 0


def test_sparse_residual_budget_refusal_releases_owner() -> None:
    valuation = 1024
    ledger = ResourceLedger()
    with pytest.raises(ValueError, match="phase budget"):
        centered_carry_signal(
            (1 << valuation) - 1,
            (valuation + 1, valuation + 2, valuation + 6),
            horizon=64,
            ledger=ledger,
            max_phase_states=1,
        )
    assert ledger.nodes == ledger.entries == 0


def test_public_carry_bellman_uses_dense_source_action(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    def forbidden(*_args: object, **_kwargs: object) -> None:
        pytest.fail("public dense action reconstructed carry phase rows")

    monkeypatch.setattr(centered_carry_future, "_even_carry_row", forbidden)
    monkeypatch.setattr(DyadicUnitPhase, "from_exponent", forbidden)
    valuation = 5
    source = (1 << valuation) - 1
    cuts = tuple(range(valuation + 1, valuation + 4))
    assert (
        main(
            [
                "collatz",
                "--seed",
                str(source),
                "--nth",
                "0",
                "--no-value",
                "--info",
                "temporal.carry-bellman",
                "--temporal-bellman-cuts",
                ",".join(map(str, cuts)),
                "--temporal-bellman-horizon",
                "4",
                "--format",
                "json",
            ]
        )
        == 0
    )
    packet = json.loads(capsys.readouterr().out)["info"]["temporal.carry-bellman"]
    assert packet["normalized_source"] == source
    assert packet["first_normalized_offset"] == 4
    assert packet["first_physical_offset"] == 8
    assert packet["corrected"]["first_normalized_offset"] is None
    precision = cuts[-1] + 1
    assert packet["corrected"]["terminal_numerator_residue"] == (
        pow(3, 4, 1 << precision) * (source + 1) - (1 << 4)
    ) % (1 << precision)


@pytest.mark.validation
def test_installed_high_cut_and_public_carry_action() -> None:
    python = os.environ.get("NUMBER_COMPILER_INSTALLED_PYTHON")
    if python is None:
        pytest.skip("set NUMBER_COMPILER_INSTALLED_PYTHON to the candidate wheel")
    env = installed_environment()
    completed = subprocess.run(
        [
            python,
            "-B",
            "-I",
            str(Path(__file__).with_name("installed_centered_subgroup_fixture.py")),
        ],
        capture_output=True,
        text=True,
        check=False,
        timeout=30,
        env=env,
    )
    assert completed.returncode == 0, completed.stderr
    assert "installed high-cut cap-one and CLI carry actions exact" in completed.stdout
