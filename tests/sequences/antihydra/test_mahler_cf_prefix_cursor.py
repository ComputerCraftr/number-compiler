"""Retained reciprocal geometry, exact first cut and transactional source checks."""

from __future__ import annotations

from collections.abc import Callable
from random import Random

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields.ordered_matrix import Matrix2
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.antihydra import mahler_cf_reciprocal_tile as tiles
from number_compiler.sequences.antihydra import mahler_continued_fraction_cylinder as cf
from number_compiler.sequences.antihydra.mahler_cf_prefix_cursor import (
    ReciprocalPrefixCursor,
    denominator_target,
    safe_take,
)
from number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks import (
    Pow5OrderedBlockSource,
)


def test_bit_bound_never_crosses_possible_cut() -> None:
    rng = Random(196)
    for _ in range(5000):
        prefix = Matrix2.identity()
        for _ in range(rng.randrange(80)):
            prefix = prefix.multiply(Matrix2.digit(rng.randrange(1, 11)))
        horizon = rng.randrange(4097)
        cap = rng.randrange(1, 129)
        target = denominator_target(horizon)
        n = safe_take(prefix, cap, target)
        assert 1 <= n <= cap
        q, r, _, _ = prefix.entries
        for _ in range(1, n):
            q, r = 10 * q + r, q
            assert q * (q + r) < target


def test_exact_cut_and_no_unrequested_fold(monkeypatch: pytest.MonkeyPatch) -> None:
    from number_compiler.sequences.antihydra import mahler_cf_low_period as low

    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_RECIPROCAL", "1")
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_CONTINUANT", "1")
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_DYADIC", "1")
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_PREFIX_CURSOR", "0")
    expected = cf.continued_fraction_cylinder(4096, 20000, ledger=ResourceLedger())
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_PREFIX_CURSOR", "1")
    issued: list[tuple[int, int, bool]] = []
    touched: list[int] = []
    original_post = tiles.ReciprocalTile.__post_init__
    original_segment = tiles.ReciprocalTile.segment
    original_interval = low.low_interval_response

    def source_offset(tile: tiles.ReciprocalTile) -> int:
        assert tile.first_exponent is not None
        return sum(len(str(5**n)) for n in range(1, tile.first_exponent)) + tile.start

    def post(tile: tiles.ReciprocalTile) -> None:
        original_post(tile)
        issued.append((source_offset(tile), tile.length, tile.defer_product))
        if not tile.defer_product:
            touched.extend(
                range(source_offset(tile), source_offset(tile) + tile.length)
            )

    def segment(tile: tiles.ReciprocalTile, begin: int, length: int) -> Matrix2:
        if tile.defer_product:
            touched.extend(
                range(source_offset(tile) + begin, source_offset(tile) + begin + length)
            )
        return original_segment(tile, begin, length)

    def interval(
        exponent: int,
        length: int,
        trailing: int,
        *,
        reserve_bits: Callable[[int], None],
    ) -> Matrix2:
        start = sum(len(str(5**n)) for n in range(1, exponent))
        start += len(str(5**exponent)) - trailing - length
        touched.extend(range(start, start + length))
        return original_interval(exponent, length, trailing, reserve_bits=reserve_bits)

    monkeypatch.setattr(tiles.ReciprocalTile, "__post_init__", post)
    monkeypatch.setattr(tiles.ReciprocalTile, "segment", segment)
    monkeypatch.setattr(low, "low_interval_response", interval)
    ledger = ResourceLedger()
    result = cf.continued_fraction_cylinder(4096, 20000, ledger=ledger)
    assert result == expected and result["coefficient_count"] == 540
    from tests.sequences.antihydra.test_mahler_cf_cylinder import literal_forces
    from tests.sequences.antihydra.test_mahler_continued_fraction import literal_matrix

    digits: list[int] = []
    exponent = 1
    while len(digits) < 540:
        digits.extend(int(d) for d in str(5**exponent))
        exponent += 1
    assert result["matrix"] == literal_matrix(digits[:540])
    assert literal_forces(literal_matrix(digits[:540]), 4096)
    assert not literal_forces(literal_matrix(digits[:539]), 4096)
    assert touched == list(range(540))
    assert len(issued) == 11
    assert any(deferred for _, _, deferred in issued)
    assert sum(length for _, length, _ in issued) > 540
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("dyadic", ["0", "1"])
@pytest.mark.parametrize("shared", [True, False])
def test_full_packets_and_budget_controls(
    monkeypatch: pytest.MonkeyPatch, dyadic: str, shared: bool
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_RECIPROCAL", "1")
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_CONTINUANT", "1")
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_DYADIC", dyadic)
    fixtures = [
        (0, 1),
        (64, 128),
        (255, 128),
        (256, 128),
        (512, 128),
        (1024, 135),
        (1024, 136),
        (1024, 20000),
        (2048, 268),
        (2048, 269),
        (4096, 539),
        (4096, 540),
        (4096, 20000),
    ]
    rng = Random(17)
    fixtures += [(rng.randrange(256, 4097), rng.randrange(128, 700)) for _ in range(20)]
    for h, cap in fixtures:
        for nodes in (None, 10000):
            packets: list[dict[str, object]] = []
            for enabled in ("0", "1"):
                monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_PREFIX_CURSOR", enabled)
                ledger = ResourceLedger(max_nodes=nodes)
                packets.append(
                    cf.continued_fraction_cylinder(
                        h, cap, ledger=ledger, shared_cache=shared
                    )
                )
                assert ledger.nodes == ledger.entries == 0
            assert packets[0] == packets[1]


def test_partial_segment_retry_and_source_binding(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    ledger = ResourceLedger(max_nodes=10000)
    with Pow5OrderedBlockSource(ledger, reciprocal=True) as owner:
        # A small horizon gives a one-coefficient demand from a wider window.
        cursor = ReciprocalPrefixCursor(owner, 1)
        identity = Matrix2.identity()
        original = tiles.ReciprocalTile.segment

        def interrupt(tile: tiles.ReciprocalTile, start: int, length: int) -> Matrix2:
            if tile.defer_product:
                raise KeyboardInterrupt("clip interrupted")
            return original(tile, start, length)

        with monkeypatch.context() as mp:
            mp.setattr(tiles.ReciprocalTile, "segment", interrupt)
            with pytest.raises(KeyboardInterrupt, match="clip interrupted"):
                cursor.next_slice(4, 100, identity)
            assert cursor.position == 0
            retained = cursor.window
            reserved = ledger.nodes
        first = cursor.next_slice(4, 100, identity)
        assert cursor.window is retained and ledger.nodes == reserved
        assert first.product == Matrix2.digit(6)
        tile = object.__getattribute__(owner, "_tile")
        assert tile.defer_product and tile.retained_product is None
        object.__setattr__(tile, "quotient", 6)
        with pytest.raises(ValueError, match="source binding changed"):
            _ = first.product
    assert ledger.nodes == ledger.entries == 0


def test_exhausted_window_and_stale_geometry() -> None:
    ledger = ResourceLedger()
    with Pow5OrderedBlockSource(ledger, reciprocal=True) as owner:
        first = owner.next_block(4, 100, prefix_limit=1)
        assert first.prefix(1) == Matrix2.digit(6)
        owner.next_block(2, 100, prefix_limit=1)
        with pytest.raises(ValueError, match="stale or foreign"):
            first.prefix(1)
    assert ledger.nodes == ledger.entries == 0


def test_tight_ledger_fallback(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_PREFIX_CURSOR", "1")
    ledger = ResourceLedger(max_nodes=16)
    with pytest.raises(BlockContextBudgetExceeded):
        cf.continued_fraction_cylinder(4096, 20000, ledger=ledger)
    assert ledger.nodes == ledger.entries == 0


def test_retained_window_reservation_refusal_keeps_previous_geometry() -> None:
    ledger = ResourceLedger(max_nodes=10000)
    with Pow5OrderedBlockSource(ledger, reciprocal=True) as owner:
        first = owner.next_block(4, 100, prefix_limit=1)
        expected = first.prefix(2)
        before = ledger.nodes
        holder = ledger.register("test occupied source ledger", "control")
        ledger.reserve(holder, nodes=10000 - before)
        with pytest.raises(BlockContextBudgetExceeded):
            owner.next_block(4, 100, prefix_limit=1)
        assert first.prefix(2) == expected
        assert ledger.nodes == 10000
        ledger.release(holder, nodes=10000 - before)
        assert ledger.nodes == before
    assert ledger.nodes == ledger.entries == 0
