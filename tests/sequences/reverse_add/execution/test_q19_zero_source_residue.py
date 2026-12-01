"""The decimal zero source has a source-bound constant dyadic action."""

from __future__ import annotations

import json

import pytest

from number_compiler.api.cli import main
from number_compiler.resources.metric_keys import reverse_add as keys
from number_compiler.sequences.reverse_add.admission.source_workspace import (
    ReverseSourceImageWorkspace,
)
from number_compiler.sequences.reverse_add.execution.power import ReverseAddPoweredTerm


@pytest.mark.parametrize("generation", (0, 1, 64, 65536, 10**100 + 23))
@pytest.mark.parametrize("bits", (1, 18, 128))
def test_zero_source_dyadic_reads_skip_images_and_native_work(
    generation: int, bits: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    def forbidden(*args: object, **kwargs: object) -> None:
        pytest.fail("zero dyadic action constructed a source workspace")

    monkeypatch.setattr(ReverseAddPoweredTerm, "source_workspace", forbidden)
    term = ReverseAddPoweredTerm(0, generation, shared_cache=False)
    assert term.modular_residue(1 << bits) == 0
    assert term.modular_residue(1 << bits) == 0
    counters = term.resource_ledger.counters
    assert counters[keys.REVERSE_Q19_DYADIC_ZERO_SOURCE_READS] == 2
    assert not any(
        counters.get(name, 0)
        for name in (
            "source_image_publications",
            "reverse_q19_primitive_pair_applications",
            "reverse_q19_punctured_native_decimal_ticks",
            "reverse_output_stream_emitted_digits",
        )
    )


def test_zero_guard_rejects_mutated_source_binding() -> None:
    term = ReverseAddPoweredTerm(0, 100, shared_cache=False)
    term.seed = 1
    with pytest.raises(ValueError, match="source/action binding changed"):
        term.modular_residue(1 << 18)
    assert (
        keys.REVERSE_Q19_DYADIC_ZERO_SOURCE_READS not in term.resource_ledger.counters
    )


def test_zero_guard_checks_existing_workspace_lifecycle() -> None:
    term = ReverseAddPoweredTerm(0, 100, shared_cache=False)
    workspace = term.source_workspace()
    assert term.modular_residue(1 << 18) == 0
    workspace.dispose()
    with pytest.raises(ValueError, match="disposed reverse source workspace"):
        term.modular_residue(1 << 18)


@pytest.mark.parametrize(
    ("seed", "base", "modulus"), ((1, 10, 1 << 18), (0, 2, 1 << 18), (0, 10, 7))
)
def test_nonadmitted_sources_and_moduli_use_exact_fallback(
    seed: int, base: int, modulus: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    seen: list[int] = []
    original = ReverseSourceImageWorkspace.modular_residue

    def observe(workspace: ReverseSourceImageWorkspace, value: int) -> int:
        seen.append(value)
        return original(workspace, value)

    monkeypatch.setattr(ReverseSourceImageWorkspace, "modular_residue", observe)
    term = ReverseAddPoweredTerm(seed, 3, base=base, shared_cache=False)
    value = seed
    for _ in range(3):
        digits: list[int] = []
        quotient = value
        while quotient:
            quotient, digit = divmod(quotient, base)
            digits.append(digit)
        reflected = 0
        for digit in digits:
            reflected = reflected * base + digit
        value += reflected
    assert term.modular_residue(modulus) == value % modulus
    assert seen == [modulus]
    assert (
        keys.REVERSE_Q19_DYADIC_ZERO_SOURCE_READS not in term.resource_ledger.counters
    )


def test_public_zero_dyadic_observation_publishes_source_read(
    capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    def forbidden(*args: object, **kwargs: object) -> None:
        pytest.fail("zero observation built an intermediate source image")

    monkeypatch.setattr(ReverseAddPoweredTerm, "source_workspace", forbidden)
    assert (
        main(
            [
                "reverse-add",
                "--seed",
                "0",
                "--nth",
                "1024",
                "--no-value",
                "--info",
                "arithmetic.modular",
                "--arithmetic-modular-kind",
                "dyadic",
                "--arithmetic-dyadic-bits",
                "18",
                "--info",
                "metrics",
                "--format",
                "json",
            ],
            shared_cache=False,
        )
        == 0
    )
    packet = json.loads(capsys.readouterr().out)
    assert packet["value"] is None
    assert packet["info"]["arithmetic.modular"]["views"]["dyadic"]["value"] == {
        "modulus": 1 << 18,
        "residue": 0,
    }
    execution = packet["info"]["metrics"]["execution_metrics"]
    assert execution["observations"]["reverse_q19_dyadic_zero_source_reads"] == 1
    assert "construction" not in execution
