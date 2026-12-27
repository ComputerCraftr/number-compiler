"""Symbolic binary source returns retain both ordered carry halves."""

from dataclasses import replace

import pytest

from number_compiler.sequences.reverse_add.admission.binary_core_phase import (
    BinaryCorePhase,
    certify,
    recognize_core,
)
from number_compiler.sequences.reverse_add.execution.power import ReverseAddPoweredTerm


def reverse_step(value: int) -> int:
    return value + int(bin(value)[2:][::-1], 2)


def source(core: str, k: int) -> int:
    return int("10" + "1" * k + core + "0" * k, 2)


@pytest.mark.parametrize("core", ("01", "010", "00010", "0100101101"))
def test_both_return_halves_follow_ordered_literal_steps(core: str) -> None:
    assert certify(tuple(map(int, core))) is not None
    for k in (len(core) + 3, len(core) + 4, len(core) + 17):
        value = source(core, k)
        phase = recognize_core(value)
        assert phase is not None and phase.k == k
        for step in range(8):
            observed = phase.jump(step)
            assert observed.width == value.bit_length()
            assert bytes(observed.iter_digits()) == bytes(
                (value >> i) & 1 for i in range(value.bit_length())
            )
            for modulus in (1, 2, 3, 97, 1_000_003):
                assert observed.residue(modulus) == value % modulus
            value = reverse_step(value)


def test_core_requires_the_whole_return_and_exact_threshold() -> None:
    assert certify(tuple(map(int, "001"))) is None
    assert recognize_core(source("010", 5)) is None
    phase = recognize_core(source("010", 6))
    assert phase is not None
    # The first half does not preserve this same-core C1 shape; its second
    # half is checked independently before the four-step return is accepted.
    halfway = source("010", 6)
    halfway = reverse_step(reverse_step(halfway))
    assert halfway != int("10" + "1" * 6 + "010" + "0" * 7, 2)
    assert phase.jump(4).k == 7


def test_first_half_alone_does_not_certify_the_return() -> None:
    core, k = "101", 6
    original = source(core, k)
    half = reverse_step(reverse_step(original))
    assert half == int("10" + "1" * k + core + "0" * (k + 1), 2)
    full = reverse_step(reverse_step(half))
    assert full != source(core, k + 1)
    assert certify(tuple(map(int, core))) is None
    assert recognize_core(original) is None


def test_core_descriptor_rejects_forgery_and_invalid_arguments() -> None:
    phase = recognize_core(source("010", 6))
    assert phase is not None
    altered = bytes([phase.phases[0] ^ 1]) + phase.phases[1:]
    with pytest.raises(ValueError, match="binary core phase"):
        replace(phase, phases=altered)
    with pytest.raises(ValueError, match="binary core phase"):
        BinaryCorePhase(phase.core, 5, 0, phase.phases)
    for steps in (-1, True):
        with pytest.raises(ValueError, match="extent"):
            phase.jump(steps)
    for modulus in (0, -1, True):
        with pytest.raises(ValueError, match="modulus"):
            phase.residue(modulus)
    with pytest.raises(IndexError):
        phase.digit(True)
    distant = phase.jump(10**50)
    assert distant.width > 10**49
    assert distant.digit(0) in (0, 1)
    assert 0 <= distant.residue(1_000_003) < 1_000_003


@pytest.mark.parametrize("seed,entry", ((16, 540), (64, 26), (74, 88), (98, 78)))
def test_production_entry_and_selected_readout(seed: int, entry: int) -> None:
    value = seed
    for _ in range(1000):
        value = reverse_step(value)
    term = ReverseAddPoweredTerm(seed, 1000, base=2, max_context_nodes=10_000)
    try:
        width = term.width()
        assert width == value.bit_length()
        assert all(
            term.digit(i) == (value >> i) & 1 for i in (0, 1, width // 2, width - 1)
        )
        assert term.modular_residue(1_000_003) == value % 1_000_003
        assert (
            term.resource_ledger.counters["reverse_small_radix_binary_entry_rows"]
            == entry
        )
        assert (
            term.resource_ledger.counters[
                "reverse_small_radix_binary_powered_publications"
            ]
            == 1
        )
        workspace = term.source_workspace()
        assert workspace.ledger.audit_payload_contracts().owns_root(
            "reverse_add", workspace
        )
    finally:
        workspace = term.source_workspace()
        workspace.dispose()
        assert workspace.ledger.nodes == workspace.ledger.entries == 0


def test_unfunded_certificate_keeps_original_64_row_fallback() -> None:
    term = ReverseAddPoweredTerm(16, 1000, base=2, max_context_nodes=1000)
    try:
        assert term.width() == 532
        assert (
            term.resource_ledger.counters["reverse_small_radix_binary_entry_rows"] == 64
        )
        assert not term.resource_ledger.counters.get(
            "reverse_small_radix_binary_powered_publications", 0
        )
    finally:
        workspace = term.source_workspace()
        workspace.dispose()
        assert workspace.ledger.nodes == workspace.ledger.entries == 0


def test_integer_cli_reads_the_certified_core(
    capsys: pytest.CaptureFixture[str],
) -> None:
    from number_compiler.api.cli import main

    value = 16
    for _ in range(1000):
        value = reverse_step(value)
    assert (
        main(
            [
                "reverse-add",
                "--seed",
                "16",
                "--base",
                "2",
                "--nth",
                "1000",
                "--output-base",
                "2",
            ]
        )
        == 0
    )
    assert capsys.readouterr().out.strip() == bin(value)[2:]
