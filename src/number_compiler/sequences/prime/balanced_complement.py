"""Exact selected complementary-layout readout for one issued prime."""

from __future__ import annotations

from dataclasses import dataclass
from typing import TYPE_CHECKING

from number_compiler.arithmetic.fields.ordered_matrix import (
    MatrixEntries,
    multiply_entries,
)
from number_compiler.sequences.prime.ordered_hex_carry import (
    carry_run_pair,
    repeat_hex_digit,
)

if TYPE_CHECKING:
    from number_compiler.sequences.prime.coprime_rank import CoprimeRankDAG


@dataclass(frozen=True, slots=True)
class ComplementaryReadout:
    """Actual emitted histogram and physical most-significant-first CF matrix."""

    prime: int
    histogram: tuple[int, ...]
    matrix_mod25: MatrixEntries
    carry_updates: int
    powered_positions: int


def read_complementary(
    rank: CoprimeRankDAG, prime: int, histogram: tuple[int, ...]
) -> ComplementaryReadout:
    """Read the donor's alternative layout, without opening repeated digits."""
    remaining = list(histogram)
    pairs = sorted(
        ((d, min(remaining[d - 1], remaining[14 - d])) for d in range(1, 15, 2)),
        key=lambda item: (-item[1], item[0]),
    )
    pairs = [(d, length) for d, length in pairs if length]
    for digit, length in pairs:
        remaining[digit - 1] -= length
        remaining[14 - digit] -= length
    bridge = remaining[14]
    remaining[14] = 0
    runs = pairs + [(15, bridge)] + [(15 - d, length) for d, length in pairs]
    runs += [(d, remaining[d - 1]) for d in range(14, 0, -1)]
    output = [0] * 16
    matrix: MatrixEntries = (1, 0, 0, 1)
    carry = updates = powered = 0
    width = (prime.bit_length() + 3) // 4
    for digit, length in runs:
        if not length:
            continue
        # A base-16 carry contracts each transient; charge its maximum
        # possible openings before asking for the exact fixed-run fragments.
        rank.charge_many(
            min(length, width + 2), prime.bit_length() + length.bit_length()
        )
        carry, _, fragments = carry_run_pair(prime, digit, digit, length, carry, carry)
        updates += len(fragments)
        for emitted, _, count in fragments:
            # Fixed-ring digit tables contain at most 100 entries. Charge a
            # cold construction on every powered fragment, including warm hits.
            rank.charge_many(101 if count > 1 else 1, count.bit_length())
            output[emitted] += count
            if count > 1:
                powered += count
            factor = (
                repeat_hex_digit(emitted, count) if count > 1 else (emitted, 1, 1, 0)
            )
            a, b, c, d = multiply_entries(factor, matrix)
            matrix = (a % 25, b % 25, c % 25, d % 25)
    while carry:
        rank.charge()
        carry, emitted = divmod(carry, 16)
        output[emitted] += 1
        a, b, c, d = multiply_entries((emitted, 1, 1, 0), matrix)
        matrix = (a % 25, b % 25, c % 25, d % 25)
    return ComplementaryReadout(prime, tuple(output), matrix, updates, powered)
