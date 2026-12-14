"""Independent physical decimal and source-owner tests of the Pow5 donor port."""

from random import Random
from unittest.mock import patch

import pytest

from number_compiler.arithmetic.automata.lucas_rank import MaskedFace
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import LedgerReservation, ResourceLedger
from number_compiler.sequences.antihydra.mahler_cf_lucas_carry import (
    settled_lucas_defect,
)
from number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks import (
    Pow5OrderedBlockSource,
)


def _point(word: int, width: int, p: int) -> int:
    a, b, c, d = 1, 0, 0, 1
    for ch in f"{word:0{width}d}":
        z = int(ch) + 1
        a, b, c, d = (a * z + b) % 5, a, (c * z + d) % 5, c
    x, y = (1, 0) if p == 5 else (p, 1)
    xx, yy = (a * x + b * y) % 5, (c * x + d * y) % 5
    return xx * pow(yy, -1, 5) % 5 if yy else 5


def _literal(cut: int, width: int, rows: tuple[int, int], face: MaskedFace) -> int:
    result = 0
    for u in range(1 << (cut - 3)):
        if u & ~face.free != face.fixed:
            continue
        words = tuple(
            (1 + 4 * u)
            * pow(5, r, 1 << cut)
            % (1 << cut)
            * 5**cut
            // 10 ** (cut - width)
            for r in rows
        )
        for p in range(6):
            result ^= (_point(words[0], width, p) != _point(words[1], width, p)) << p
    return result


def _interval_oracle(cut: int, width: int, stop: int) -> int:
    denominator = 1 << (cut - width)
    scales = (5**width, 5 ** (width + 1))
    left = result = 0
    while left < stop:
        values = tuple(s * (1 + 4 * left) // denominator for s in scales)
        right = min(
            stop,
            *(
                -((s - (v + 1) * denominator) // (4 * s))
                for s, v in zip(scales, values, strict=True)
            ),
        )
        if (right - left) & 1:
            words = tuple(v % 10**width for v in values)
            result ^= int(_point(words[0], width, 0) != _point(words[1], width, 0))
        left = right
    return result


def test_random_physical_faces() -> None:
    rng = Random(381)
    ledger = ResourceLedger()
    owner = ledger.register("test-lucas", "observer-scratch")
    for _ in range(400):
        cut = rng.randrange(4, 11)
        width = rng.randrange(1, cut + 1)
        free = rng.randrange(1 << (cut - 3))
        fixed = rng.randrange(1 << (cut - 3)) & ~free
        row = rng.randrange(8)
        rows = (row, row + rng.randrange(4))
        face = MaskedFace(free, fixed)
        with LedgerReservation(ledger, owner) as scratch:
            result = settled_lucas_defect(cut, cut, width, rows, face, scratch)
        assert result.parity_mask == _literal(cut, width, rows, face)
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("width", (3, 4))
def test_deep_prefix_rank_before_carry_stages(width: int) -> None:
    cut = 4096
    stop = 1 << (cut - 4)
    ledger = ResourceLedger()
    owner = ledger.register("test-deep-lucas", "observer-scratch")
    with LedgerReservation(ledger, owner) as scratch:
        result = settled_lucas_defect(
            cut, cut, width, (0, 1), MaskedFace(stop - 1), scratch, sector=0
        )
    assert result.parity_mask == _interval_oracle(cut, width, stop)
    assert result.prefix_bits == cut - 3 - width and result.stages == width
    assert result.rank_intervals == 5 ** (width + 1)
    assert result.work < 1_000_000
    assert ledger.nodes == ledger.entries == 0


def test_live_source_owner_without_suffix_actions_and_rollback() -> None:
    ledger = ResourceLedger()
    with Pow5OrderedBlockSource(ledger, reciprocal=True) as source:
        source.row_digits(7, max_bits=100)
        block = source.next_block(1, 100, prefix_limit=1)
        face = MaskedFace(15, 16)
        before = ledger.nodes, ledger.entries
        with patch.object(
            Pow5OrderedBlockSource,
            "checked_segment",
            side_effect=AssertionError("suffix acquisition"),
        ):
            result = block.lucas_projective_defect(8, 5, (0, 1), face)
            assert result.parity_mask == _literal(8, 5, (0, 1), face)
            with pytest.raises(BlockContextBudgetExceeded):
                block.lucas_projective_defect(8, 5, (0, 1), face, max_work=50)
        assert (ledger.nodes, ledger.entries) == before
        source.next_block(1, 100, prefix_limit=1)
        with pytest.raises((ValueError, RuntimeError)):
            block.lucas_projective_defect(8, 5, (0, 1), face)
    assert ledger.nodes == ledger.entries == 0
