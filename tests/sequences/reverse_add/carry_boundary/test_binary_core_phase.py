"""Symbolic binary source returns retain both ordered carry halves."""

from dataclasses import replace

import pytest

from number_compiler.sequences.reverse_add.admission.binary_core_phase import (
    BinaryCorePhase,
    certify,
    recognize_core,
)
from number_compiler.sequences.reverse_add.admission.binary_sheath_phase import (
    BinarySheathPhase,
    recognize_sheath,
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
        check_literal_run(phase, value, 8)


def check_literal_run(
    phase: BinaryCorePhase | BinarySheathPhase, value: int, steps: int
) -> None:
    for step in range(steps):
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
def test_production_entry_and_selected_readout(
    seed: int, entry: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    # Retain the original four-tick verifier with experimental discovery off.
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_BINARY_SHEATH", raising=False)
    check_publication(seed, entry, experimental=False)


def check_publication(seed: int, entry: int, *, experimental: bool) -> None:
    value = literal_entry(seed, 1000)
    term = ReverseAddPoweredTerm(seed, 1000, base=2, max_context_nodes=10_000)
    try:
        width = term.width()
        assert width == value.bit_length()
        assert all(
            term.digit(i) == (value >> i) & 1 for i in (0, 1, width // 2, width - 1)
        )
        assert term.modular_residue(1_000_003) == value % 1_000_003
        counters = term.resource_ledger.counters
        assert counters["reverse_small_radix_binary_entry_rows"] == entry
        assert counters["reverse_small_radix_physical_rows"] == entry
        if experimental:
            assert 1 <= counters["reverse_small_radix_binary_sheath_attempts"] <= 64
        else:
            assert not counters.get("reverse_small_radix_binary_sheath_attempts", 0)
        assert counters["reverse_small_radix_binary_powered_publications"] == 1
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


def literal_entry(seed: int, steps: int) -> int:
    for _ in range(steps):
        seed = reverse_step(seed)
    return seed


@pytest.mark.parametrize("seed,entry", ((16, 182), (64, 12), (74, 32), (98, 30)))
def test_asymmetric_two_edge_cycle_matches_literal(seed: int, entry: int) -> None:
    value = literal_entry(seed, entry)
    phase = recognize_sheath(value)
    assert phase is not None
    assert phase.jump(4).k == phase.k + 1
    check_literal_run(phase, value, 32)


def test_k_two_width_padding_and_two_real_edges() -> None:
    # Core 0001, k=2, d=1 exercises empty k-2 runs and padded C/S words.
    value = 1416
    phase = recognize_sheath(value)
    assert phase is not None and phase.k == 2
    for step in range(12):
        current = phase.jump(step)
        assert bytes(current.iter_digits()) == bytes(
            (value >> position) & 1 for position in range(value.bit_length())
        )
        value = reverse_step(value)


def test_half_only_witness_and_forged_cycle_are_rejected() -> None:
    core, k = "101", 6
    original = int("10" + "1" * k + core + "0" * k, 2)
    halfway = reverse_step(reverse_step(original))
    assert halfway == int("10" + "1" * k + core + "0" * (k + 1), 2)
    assert reverse_step(reverse_step(halfway)) != int(
        "10" + "1" * (k + 1) + core + "0" * (k + 1), 2
    )
    assert recognize_sheath(original) is None
    phase = recognize_sheath(1416)
    assert phase is not None
    altered = phase.certificate[:-1] + bytes([phase.certificate[-1] ^ 1])
    with pytest.raises(ValueError, match="binary sheath"):
        replace(phase, certificate=altered)
    with pytest.raises(ValueError, match="binary sheath"):
        BinarySheathPhase(phase.certificate, 1, 0, 0)
    for steps in (-1, True):
        with pytest.raises(ValueError, match="extent"):
            phase.jump(steps)
    for modulus in (0, -1, True):
        with pytest.raises(ValueError, match="modulus"):
            phase.residue(modulus)


@pytest.mark.parametrize("seed,entry", ((16, 182), (64, 12), (74, 32), (98, 30)))
def test_source_owner_publishes_earlier_certified_cycle(
    seed: int, entry: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BINARY_SHEATH", "1")
    check_publication(seed, entry, experimental=True)


def test_declined_sheath_keeps_incumbent_core(monkeypatch: pytest.MonkeyPatch) -> None:
    from number_compiler.sequences.reverse_add.admission import binary_sheath_phase

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BINARY_SHEATH", "1")

    def decline(_value: int) -> None:
        return None

    monkeypatch.setattr(binary_sheath_phase, "recognize_sheath", decline)
    value = literal_entry(16, 1000)
    term = ReverseAddPoweredTerm(16, 1000, base=2, max_context_nodes=10_000)
    try:
        assert term.width() == value.bit_length()
        assert term.modular_residue(1_000_003) == value % 1_000_003
        counters = term.resource_ledger.counters
        assert counters["reverse_small_radix_binary_entry_rows"] == 540
        assert counters["reverse_small_radix_binary_powered_publications"] == 1
        assert counters["reverse_small_radix_binary_sheath_attempts"] == 64
    finally:
        workspace = term.source_workspace()
        workspace.dispose()
        assert workspace.ledger.nodes == workspace.ledger.entries == 0
