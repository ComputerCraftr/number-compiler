"""Exercise the weighted gain receiver on the authenticated arithmetic source."""

from __future__ import annotations

import json
from collections.abc import Sequence
from random import Random
from unittest.mock import patch

import pytest

from number_compiler.api.cli import main
from number_compiler.arithmetic.fields.gain_coefficient import (
    GainWork,
    gain_prefix_extent,
)
from number_compiler.sequences.antihydra.arithmetic_images import (
    AntihydraArithmeticImageWorkspace,
)
from number_compiler.sequences.antihydra.runtime import AntihydraArithmeticTerm
from tests.support.gain_reference import gain_reference, literal_gain


@pytest.mark.parametrize(
    ("horizon", "order", "precision"), ((70, 20, 32), (128, 50, 64))
)
@pytest.mark.parametrize("shifted", (False, True))
def test_gain_uses_issued_transfer_before_opening_branches(
    horizon: int,
    order: int,
    precision: int,
    shifted: bool,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_ANTIHYDRA_GAIN_ADJOINT", "1")
    term = AntihydraArithmeticTerm(
        gain_prefix_extent(horizon, order, precision), shared_cache=False
    )
    with patch.object(
        AntihydraArithmeticImageWorkspace,
        "branch_segments",
        side_effect=AssertionError("opened source branches"),
    ):
        result = term.gain_coefficient(horizon, order, precision, shifted=shifted)
    assert result.value == literal_gain(horizon, order, precision, excess=shifted)
    assert not term.physical_run_published
    assert term.published_result is None


def test_gain_adjoint_rejects_mutated_source(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_ANTIHYDRA_GAIN_ADJOINT", "1")
    term = AntihydraArithmeticTerm(32, shared_cache=False)
    workspace = term.arithmetic_image()
    source = workspace.sources[workspace.root_source.local_id]
    object.__setattr__(source, "residue", source.residue ^ 1)
    with pytest.raises(ValueError):
        term.gain_coefficient(70, 20, 32)


def test_low_work_budget_keeps_exact_existing_path(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_ANTIHYDRA_GAIN_ADJOINT", "1")
    term = AntihydraArithmeticTerm(32, shared_cache=False)
    with patch(
        "number_compiler.sequences.antihydra.gain_hasse.contract_carry_adjoint",
        side_effect=AssertionError("small demand entered adjoint"),
    ):
        result = term.gain_coefficient(70, 20, 32, max_work=10_000)
    assert result.value == literal_gain(70, 20, 32)


def test_adjoint_scratch_refusal_reuses_exact_fallback(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.contracts.block_effect import (
        BlockContextBudgetExceeded,
    )
    from number_compiler.hashlife.execution.dyadic_return_runs import (
        RunArithmeticWorkspace,
    )

    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_ANTIHYDRA_GAIN_ADJOINT", "1")
    original = RunArithmeticWorkspace.require_bits
    calls = 0

    def refuse_extra_scratch(scratch: RunArithmeticWorkspace, bits: int) -> None:
        nonlocal calls
        if scratch.prefix == "antihydra_gain_hasse":
            calls += 1
            if calls == 2:
                raise BlockContextBudgetExceeded("injected temporary admission refusal")
        original(scratch, bits)

    monkeypatch.setattr(RunArithmeticWorkspace, "require_bits", refuse_extra_scratch)
    term = AntihydraArithmeticTerm(32, shared_cache=False)
    with patch(
        "number_compiler.sequences.antihydra.gain_hasse.contract_carry_adjoint",
        side_effect=AssertionError("refused adjoint entered"),
    ):
        result = term.gain_coefficient(70, 20, 32)
    assert result.value == literal_gain(70, 20, 32)


def test_near_work_limit_uses_already_computed_covector(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    rng = Random(22)
    horizon = (1 << 1023) | rng.getrandbits(1023)
    # Keep a nonzero Lucas-supported coefficient: the old random order
    # is now proved identically zero before the factorial/adjoint path.
    order = ((1 << 1022) | rng.getrandbits(1022)) & horizon
    precision = 128
    extent = gain_prefix_extent(horizon, order, precision)
    baseline = AntihydraArithmeticTerm(
        extent, shared_cache=False, max_cache_entries=32768
    ).gain_coefficient(horizon, order, precision)
    assert baseline.work_units > 100_000
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_ANTIHYDRA_GAIN_ADJOINT", "1")
    term = AntihydraArithmeticTerm(extent, shared_cache=False, max_cache_entries=32768)
    with patch(
        "number_compiler.sequences.antihydra.gain_hasse.contract_carry_adjoint",
        side_effect=AssertionError("over-budget adjoint was entered"),
    ):
        result = term.gain_coefficient(
            horizon, order, precision, max_work=baseline.work_units
        )
    assert result.value == baseline.value
    assert result.work_units == baseline.work_units


def test_real_small_cache_admits_original_gain(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_ANTIHYDRA_GAIN_ADJOINT", "1")
    term = AntihydraArithmeticTerm(32, max_cache_entries=512, shared_cache=False)
    with patch(
        "number_compiler.sequences.antihydra.gain_hasse.contract_carry_adjoint",
        side_effect=AssertionError("tight-cache adjoint was entered"),
    ):
        result = term.gain_coefficient(70, 20, 32)
    assert result.value == literal_gain(70, 20, 32)
    assert term.ledger.peak_nodes <= 512 + 32


def test_terminal_work_estimate_is_exact() -> None:
    from number_compiler.arithmetic.fields.gain_coefficient import GainWork
    from number_compiler.arithmetic.fields.weighted_carry_adjoint import (
        adjoint_work,
        contract_carry_adjoint,
    )

    for width in (0, 1, 7, 8, 9, 15, 16, 31, 32, 127, 128):
        work = GainWork(10_000)
        assert contract_carry_adjoint(0, (1,) * width, 16, work=work) == 0
        assert work.used == adjoint_work(width)


def test_public_gain_cli_reads_issued_transfer(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_ANTIHYDRA_GAIN_ADJOINT", "1")
    with patch.object(
        AntihydraArithmeticImageWorkspace,
        "branch_segments",
        side_effect=AssertionError("public gain opened source branches"),
    ):
        assert (
            main(
                [
                    "antihydra",
                    "--nth",
                    "70",
                    "--no-value",
                    "--info",
                    "arithmetic.gain-hasse",
                    "--arithmetic-gain-order",
                    "20",
                    "--arithmetic-gain-bits",
                    "32",
                    "--format",
                    "json",
                ]
            )
            == 0
        )
    packet = json.loads(capsys.readouterr().out)
    assert packet["value"] is None
    assert packet["info"]["arithmetic.gain-hasse"]["value"] == gain_reference(
        70, 20, 32
    )


def test_gain_adjoint_rechecks_source_after_contraction(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.fields.weighted_carry_adjoint import (
        contract_carry_adjoint,
    )
    from number_compiler.sequences.antihydra import gain_hasse

    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_ANTIHYDRA_GAIN_ADJOINT", "1")
    term = AntihydraArithmeticTerm(32, shared_cache=False)
    workspace = term.arithmetic_image()
    source = workspace.sources[workspace.root_source.local_id]

    def mutate_after_read(
        correction: int, weights: Sequence[int], precision: int, *, work: GainWork
    ) -> int:
        value = contract_carry_adjoint(correction, weights, precision, work=work)
        object.__setattr__(source, "residue", source.residue ^ 1)
        return value

    monkeypatch.setattr(gain_hasse, "contract_carry_adjoint", mutate_after_read)
    with pytest.raises(ValueError, match="source publication was altered"):
        term.gain_coefficient(70, 20, 32)
    assert term.published_result is None
