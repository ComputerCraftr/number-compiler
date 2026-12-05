"""Bounded reciprocal wheel action shared by spatial HashLife and native terminals.

The only finite subset packet is over at most four *factor types*, not over
positions or survival histories. Large period multiplicities stay geometry.
"""

from __future__ import annotations

from collections.abc import Callable
from typing import TYPE_CHECKING

from number_compiler.arithmetic.contracts.input_validation import (
    is_exact_integer_tuple,
    is_exact_object_tuple,
)
from number_compiler.resources.metric_keys import prime as _prime_keys
from number_compiler.resources.owned_memo import LedgerReservation
from number_compiler.sequences.prime import balanced_count
from number_compiler.sequences.prime.ordered_rank import fixed_wheel_rank

if TYPE_CHECKING:
    from number_compiler.sequences.prime.coprime_rank import CoprimeRankDAG

MAX_BAND_DEPTH = 9


def rank_packet(
    rank: CoprimeRankDAG,
    factors: tuple[int, ...],
    cuts: tuple[tuple[int, int], ...],
    *,
    portable: bool = False,
) -> tuple[int, ...]:
    """Paired exact ranks on one authenticated prefix. All cuts share lanes.

    Caller is the existing source arena; recheck its exact factor prefix before
    projection. The native path is bounded by machine-word cuts; arbitrary
    precision uses the same formula, never a materialized wheel.
    """
    depth = len(factors)
    if depth > MAX_BAND_DEPTH or any(not 0 <= a <= b for a, b in cuts):
        raise ValueError("unsupported reciprocal rank packet")
    if depth <= 5:
        return tuple(
            fixed_wheel_rank(b, depth) - fixed_wheel_rank(a, depth) for a, b in cuts
        )
    suffix = factors[5:]
    count = 1 << len(suffix)
    # Every live factor type and paired division is charged before opening it.
    work = count * (1 + 2 * len(cuts))
    rank.charge_many(work, work * max((b.bit_length() for _, b in cuts), default=1))
    owner = rank.ledger.register(
        f"prime.wordram-{rank.ledger.owner_count}", "bounded signed rank packet"
    )
    try:
        with LedgerReservation(rank.ledger, owner) as scratch:
            scratch.reserve(nodes=3 * 16 + 3 * len(cuts))
            kernel = None if portable else balanced_count.load_kernel()
            native: (
                Callable[
                    [tuple[int, ...], tuple[tuple[int, int], ...], bool],
                    tuple[object, int],
                ]
                | None
            ) = getattr(kernel, "wheel_band", None)
            if (
                native is not None
                and len(cuts) <= 128
                and all(b < 1 << 64 for _, b in cuts)
            ):
                values, isa = native(suffix, cuts, False)
                if (
                    not is_exact_object_tuple(values)
                    or len(values) != len(cuts)
                    or isa not in (0, 1, 2)
                ):
                    raise RuntimeError("invalid native wheel packet")
                if not is_exact_integer_tuple(values) or any(
                    not 0 <= v <= b - a for v, (a, b) in zip(values, cuts, strict=True)
                ):
                    raise RuntimeError("invalid native wheel rank")
                rank.ledger.bump(_prime_keys.PRIME_SPATIAL_WORDRAM_BANDS)
                rank.ledger.bump(
                    "prime_spatial_wordram_simd_packets"
                    if isa
                    else "prime_spatial_wordram_portable_packets"
                )
                return values
            packet = [(1, 1)]
            for f in suffix:
                packet += [(d * f, -s) for d, s in packet]
            rank.ledger.bump(_prime_keys.PRIME_SPATIAL_SYMBOLIC_PACKETS)
            return tuple(
                sum(
                    s * (fixed_wheel_rank(b // d, 5) - fixed_wheel_rank(a // d, 5))
                    for d, s in packet
                )
                for a, b in cuts
            )
    finally:
        rank.ledger.mark_disposed(owner)
