from __future__ import annotations

from dataclasses import replace

import pytest

from number_compiler.arithmetic.fields.radix import digits_lsd
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import reverse_add as keys
from number_compiler.resources.metric_keys import shared as shared_keys
from number_compiler.sequences.reverse_add.admission.q19_occurrence import (
    ReversePairOutputOccurrence,
)
from number_compiler.sequences.reverse_add.carry_boundary.q19_dyadic_residue import (
    issued_q19_correction,
    issued_q19_dyadic_residue,
    reversed_carry_window,
)
from number_compiler.sequences.reverse_add.carry_boundary.q19_word_summary import (
    Q19Summary,
)
from number_compiler.sequences.reverse_add.execution.q19_output import (
    ReversePairQ19OutputOwner,
)


@pytest.mark.parametrize("length", [2, 10**100])
def test_quiet_reset_behind_a_compressed_nine_run(length: int) -> None:
    wire = Q19Summary.atom(9).repeat(length)
    lt = reversed_carry_window(Q19Summary.atom(8).then(wire), (9, 9, 8))
    gt = reversed_carry_window(Q19Summary.atom(10).then(wire), (9, 9, 8))
    assert lt[1] == gt[1] == 0
    assert (lt[0] // 10, gt[0] // 10) == (0, 11)


@pytest.mark.parametrize("seed", [1, 168, 196])
def test_issued_q19_affine_suffix(seed: int) -> None:
    owner = ReversePairQ19OutputOwner(ResourceLedger(), digits_lsd(seed, 10), base=10)
    try:
        occurrences = {1: owner.initial}
        rows = [seed]
        for tick in range(1, 96):
            rows.append(rows[-1] + int(str(rows[-1])[::-1]))
            if tick == 1:
                continue
            prior = occurrences[tick - 1]
            occurrences[tick] = owner.apply_pair_step(prior)
            action = issued_q19_correction(owner, prior, 18)
            assert (action.multiplier * rows[-2] + action.addend) % (1 << 18) == rows[
                -1
            ] % (1 << 18)
        for target in range(39, len(rows)):
            reads: list[int] = []

            def read(
                index: int, reads: list[int] = reads
            ) -> ReversePairOutputOccurrence | None:
                reads.append(index)
                return occurrences.get(index)

            before = owner.ledger.snapshot().counters
            assert issued_q19_dyadic_residue(owner, read, target, 18) == rows[
                target
            ] % (1 << 18)
            assert reads == list(range(target - 1, target - 1 - len(reads), -1))
            assert 18 <= len(reads) <= 38
            after = owner.ledger.snapshot().counters
            assert after[keys.REVERSE_Q19_DYADIC_CORRECTIONS] - before[
                keys.REVERSE_Q19_DYADIC_CORRECTIONS
            ] == len(reads)
            assert after[keys.REVERSE_Q19_DYADIC_PAIR_READS] - before[
                keys.REVERSE_Q19_DYADIC_PAIR_READS
            ] <= 19 * len(reads)
            stream_key = shared_keys.RECURSIVE_OUTPUT_STREAM_EMITTED_DIGITS
            assert after.get(stream_key, 0) == before.get(stream_key, 0)
        assert issued_q19_dyadic_residue(owner, lambda _: None, 95, 18) is None
        with pytest.raises(ValueError):
            issued_q19_correction(owner, replace(owner.initial, output_width=5), 18)
    finally:
        owner.dispose()


def test_q19_composition_requires_issued_adjacent_roots(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    owner = ReversePairQ19OutputOwner(ResourceLedger(), digits_lsd(196, 10), base=10)
    try:
        occurrences = {1: owner.initial}
        value = 196
        for tick in range(1, 70):
            value += int(str(value)[::-1])
            if tick > 1:
                occurrences[tick] = owner.apply_pair_step(occurrences[tick - 1])
        # The target is the next physical tick after the last issued pair.
        value += int(str(value)[::-1])

        def no_replay(*_args: object, **_kwargs: object) -> int:
            pytest.fail("checking adjacent Q19 roots opened a projection")

        monkeypatch.setattr(type(owner.projector), "apply", no_replay)
        assert issued_q19_dyadic_residue(owner, occurrences.get, 70, 18) == (
            value % (1 << 18)
        )
        left, other = occurrences[38], occurrences[39]
        assert (left.pair_width, left.output_width) == (
            other.pair_width,
            other.output_width,
        )
        replacement = owner.publish(owner.candidate(other.root, 38))
        forged = {**occurrences, 38: replacement}
        with pytest.raises(ValueError, match="not adjacent successors"):
            issued_q19_dyadic_residue(owner, forged.get, 70, 18)

        owner.projector.clear_caches()
        assert issued_q19_dyadic_residue(owner, occurrences.get, 70, 18) is None
    finally:
        owner.dispose()


def test_late_reset_work_control() -> None:
    reads = sweep_cells = 0
    for seed in (1, 168, 196):
        source = seed
        for _ in range(1534):
            digits = str(source)
            pairs = tuple(
                int(a) + int(b) for a, b in zip(digits, reversed(digits), strict=True)
            )
            opening = max(0, len(pairs) - 19)
            sweep_cells += len(pairs)
            reads += len(pairs) - opening
            reset = Q19Summary.identity()
            for i in range(opening - 1, -1, -1):
                reads += 1
                if pairs[i] != 9:
                    reset = Q19Summary.atom(pairs[i])
                    break
            aperture, birth = reversed_carry_window(reset, pairs[opening:])
            y = source + int(digits[::-1])
            target = y + int(str(y)[::-1])
            assert len(str(y)) - len(digits) == birth
            assert (
                (11 if birth else 2) * y - 99 * (aperture // (1 if birth else 10))
            ) % (1 << 18) == target % (1 << 18)
            source = y
    assert (reads, sweep_cells) == (91408, 1479008)


def test_padded_digits_do_not_authenticate_physical_q19_width() -> None:
    from number_compiler.sequences.reverse_add.execution.q19_broadword_publisher import (
        PackedQ19,
    )

    # In a two-column frame, the digits 01 and 10 have the same mirrored
    # pair sum. The leading zero in 01 is outside the physical source 1.
    padded_one = (1, 0)
    physical_ten = (0, 1)
    assert sum(padded_one) == sum(physical_ten) == 1
    with pytest.raises(ValueError, match="leading zero"):
        PackedQ19.from_digits(padded_one)
    assert PackedQ19.from_digits((1,)).width == 1
    assert PackedQ19.from_digits(physical_ten).width == 2

    ledger = ResourceLedger()
    first = ReversePairQ19OutputOwner(ledger, (1,), base=10)
    second = ReversePairQ19OutputOwner(ledger, physical_ten, base=10)
    try:
        assert (first.initial.pair_width, second.initial.pair_width) == (1, 2)
        assert tuple(first.iter_digits(first.initial)) == (2,)
        assert tuple(second.iter_digits(second.initial)) == (1, 1)
    finally:
        first.dispose()
        second.dispose()
    assert ledger.entries == ledger.nodes == 0


def test_same_carry_chamber_does_not_issue_an_unbounded_q19_return() -> None:
    from number_compiler.sequences.reverse_add.admission.source_chamber import (
        SameCarryChamberRejected,
        validate_same_carry_chamber,
    )
    from number_compiler.sequences.reverse_add.execution.power import (
        ReverseAddPoweredTerm,
    )

    # Seed 10 stays in this no-growth chamber through four ticks, then its
    # source width grows. A finite certificate cannot supply a late suffix.
    term = ReverseAddPoweredTerm(10, 5, shared_cache=False)
    workspace = term.source_workspace()
    source = workspace.actions.source(workspace.source)
    try:
        certificate = validate_same_carry_chamber(source, 4, workspace.ledger)
        assert certificate.width == 2 and not certificate.all_slopes_zero
        with pytest.raises(SameCarryChamberRejected):
            validate_same_carry_chamber(source, 5, workspace.ledger)
    finally:
        workspace.dispose()
