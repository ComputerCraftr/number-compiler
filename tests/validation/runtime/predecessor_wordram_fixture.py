"""Isolated native periodic tile differential for the selected wheel."""

from __future__ import annotations

from collections.abc import Sequence
from itertools import pairwise
from random import Random
from sys import argv

from number_compiler.api.sequence_compiler import CanonicalSequenceCompiler
from number_compiler.kernels import periodic_quotient_tile_kernel
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.power_numbers.predecessor_source import (
    predecessor_source,
)
from number_compiler.sequences.power_numbers.predecessor_tiles import (
    PredecessorTileReader,
)


def check_folds(negacyclic_residue: int, cyclic_residue: int) -> None:
    compiler = CanonicalSequenceCompiler()
    quotient = compiler.resolve_special_theorem("mersenne", 223).quotient_factor
    assert quotient is not None and quotient.source_recipe is not None
    assert quotient.factor == 18287
    source = quotient.source_recipe.terms[0].source
    ledger = ResourceLedger(20_000, 20_000)
    with PredecessorTileReader(source, ledger) as reader:
        negacyclic = reader.fermat_fold(16)
        assert negacyclic.residue == negacyclic_residue
        assert negacyclic.length == source.length == 156
        assert negacyclic.phase == 28
        assert reader.cyclic_fold(16) == cyclic_residue
    signed_control = predecessor_source(3, 1, k=3)
    with PredecessorTileReader(signed_control, ledger) as reader:
        assert reader.fermat_fold(6).terminal_is_minus_one
        assert reader.cyclic_fold(6) == 58


def check(arguments: Sequence[str]) -> int:
    check_folds(int(arguments[1]), int(arguments[2]))
    kernel = periodic_quotient_tile_kernel()
    if arguments[0] == "pure":
        assert kernel is None
        return 0
    if kernel is None:
        return 5

    rng = Random(322)
    for period in (7, 21):
        for _ in range(150):
            cuts = (0, *sorted(rng.sample(range(1, 64), rng.randrange(3))), 64)
            segments = tuple(
                (rng.randrange(1 << period), rng.randrange(period), end - start)
                for start, end in pairwise(cuts)
            )
            expected = sum(
                ((motif >> ((phase + bit) % period)) & 1) << (cuts[i] + bit)
                for i, (motif, phase, length) in enumerate(segments)
                for bit in range(length)
            )
            assert kernel(period, segments) == expected

    assert kernel(7, ((127, 6, 64),)) == (1 << 64) - 1
    for period, segments in (
        (3, ((1, 0, 1),)),
        (7, ()),
        (7, ((True, 0, 1),)),
        (7, ((128, 0, 1),)),
        (7, ((1, 7, 1),)),
        (21, ((1, 0, 64), (1, 0, 1))),
    ):
        try:
            kernel(period, segments)
        except (TypeError, ValueError):
            continue
        raise AssertionError("the native leaf accepted a malformed packed band")
    return 0


if __name__ == "__main__":
    raise SystemExit(check(argv[1:]))
