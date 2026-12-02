"""Read reflected affine corrections from issued Q19 pair words."""

from __future__ import annotations

from collections.abc import Callable
from typing import TYPE_CHECKING

from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.morphism_core import AffineCocycle
from number_compiler.resources.metric_keys import reverse_add as keys
from number_compiler.sequences.reverse_add.carry_boundary.q19_word_summary import (
    Q19_UPPER,
    Q19Summary,
)

if TYPE_CHECKING:
    from number_compiler.sequences.reverse_add.admission.q19_occurrence import (
        ReversePairOutputOccurrence,
    )
    from number_compiler.sequences.reverse_add.execution.q19_output import (
        ReversePairQ19OutputOwner,
    )


def reversed_carry_window(lower: Q19Summary, upper: tuple[int, ...]) -> tuple[int, int]:
    """Fold the retained most-significant coefficients in physical sweep order."""
    carry = int(lower.domain == Q19_UPPER)
    reflected = 0
    for coefficient in upper:
        carry = int(coefficient + carry >= 10)
        reflected = 10 * reflected + carry
    return reflected, carry


def issued_q19_correction(
    owner: ReversePairQ19OutputOwner,
    occurrence: ReversePairOutputOccurrence,
    bits: int,
) -> AffineCocycle[int]:
    """Issue the affine map modulo 2**bits using the nearest non-nine reset."""
    bits = require_integer(bits, "Q19 correction precision", 1)
    owner.validate_issued_occurrence(occurrence)
    width = occurrence.pair_width
    birth = occurrence.output_width - width
    if birth not in (0, 1):
        raise ValueError("invalid Q19 physical width change")
    # The most-significant carry becomes the units digit in the reflected
    # mask. In the quiet case that digit is zero and division drops it.
    aperture = min(width, bits + 1 - birth)
    start = width - aperture
    root = occurrence.root
    half = owner.published_word_summary(root).symbols
    with owner.ledger.reservation(
        owner.scratch_owner, nodes=16 * (len(owner.arena.nodes) + 1)
    ):
        lower = owner.range_summary(root, 0, min(start, half))
        if start > half:
            lower = lower.then(
                owner.range_summary(root, width - start, width - half, reverse=True)
            )
        upper = tuple(owner.pair_value_at(occurrence, i) for i in range(start, width))
    owner.ledger.bump(keys.REVERSE_Q19_DYADIC_PAIR_READS, aperture)
    reflected, terminal = reversed_carry_window(lower, upper)
    if terminal != birth:
        raise ValueError("Q19 carry reset conflicts with the issued width")
    owner.ledger.bump(keys.REVERSE_Q19_DYADIC_CORRECTIONS)
    return AffineCocycle(11 if birth else 2, -99 * (reflected // (1 if birth else 10)))


def issued_q19_dyadic_residue(
    owner: ReversePairQ19OutputOwner,
    read: Callable[[int], ReversePairOutputOccurrence | None],
    generation: int,
    bits: int,
) -> int | None:
    """Consume only available source witnesses until their quiets erase the inlet.

    The callback supplies source-authenticated occurrences on the same physical
    orbit. Issued roots are checked for cached successor adjacency without
    computing a missing projection. Their connection to the original source
    remains the callback's responsibility. Missing pair, transition, or width
    witnesses leave the caller on its exact path.
    """
    bits = require_integer(bits, "Q19 residue precision", 1)
    generation = require_integer(generation, "Q19 residue generation", 0)
    modulus = 1 << bits
    combined = AffineCocycle(1, 0)

    def multiply(left: int, right: int) -> int:
        return left * right % modulus

    def add(left: int, right: int) -> int:
        return (left + right) % modulus

    first = max(1, generation - (2 * bits + 2))
    demands: list[tuple[ReversePairOutputOccurrence, int]] = []
    live_bits = bits
    successor_width: int | None = None
    successor_root: int | None = None
    for tick in range(generation - 1, first - 1, -1):
        occurrence = read(tick)
        if occurrence is None:
            return None
        owner.validate_issued_occurrence(occurrence)
        if occurrence.temporal_steps != tick:
            raise ValueError("Q19 correction occurrence does not match its clock")
        if successor_width is not None and occurrence.output_width != successor_width:
            raise ValueError("Q19 correction apertures do not share a physical width")
        if successor_root is not None:
            cached = owner.projector.cached_application(occurrence.root)
            if cached is None:
                return None
            if cached != successor_root:
                raise ValueError("Q19 correction roots are not adjacent successors")
        successor_root = occurrence.root
        successor_width = occurrence.pair_width
        demands.append((occurrence, live_bits))
        live_bits -= int(occurrence.output_width == occurrence.pair_width)
        if not live_bits:
            break
    if live_bits:
        return None

    for occurrence, demand in demands:
        action = issued_q19_correction(owner, occurrence, demand)
        combined = action.then(combined, multiply=multiply, add=add)
    return combined.addend
