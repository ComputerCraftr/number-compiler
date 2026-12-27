"""Independent physical decimal and source-owner tests of the Pow5 donor port."""

from random import Random
from unittest.mock import patch

import pytest

from number_compiler.arithmetic.automata.lucas_rank import MaskedFace
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.kernels import native_continuant_module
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


def literal_projective_mask(
    cut: int, width: int, rows: tuple[int, int], face: MaskedFace
) -> int:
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


def _random_masks(rng: Random, cut: int) -> tuple[int, int]:
    bound = 1 << (cut - 3)
    free = rng.randrange(bound)
    return free, rng.randrange(bound) & ~free


def test_random_physical_faces() -> None:
    rng = Random(381)
    ledger = ResourceLedger()
    owner = ledger.register("test-lucas", "observer-scratch")
    for _ in range(400):
        cut = rng.randrange(4, 11)
        width = rng.randrange(1, cut + 1)
        free, fixed = _random_masks(rng, cut)
        row = rng.randrange(8)
        rows = (row, row + rng.randrange(4))
        face = MaskedFace(free, fixed)
        with LedgerReservation(ledger, owner) as scratch:
            result = settled_lucas_defect(cut, cut, width, rows, face, scratch)
        assert result.parity_mask == literal_projective_mask(cut, width, rows, face)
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
            assert result.parity_mask == literal_projective_mask(8, 5, (0, 1), face)
            with pytest.raises(BlockContextBudgetExceeded):
                block.lucas_projective_defect(8, 5, (0, 1), face, max_work=50)
        assert (ledger.nodes, ledger.entries) == before
        source.next_block(1, 100, prefix_limit=1)
        with pytest.raises((ValueError, RuntimeError)):
            block.lucas_projective_defect(8, 5, (0, 1), face)
    assert ledger.nodes == ledger.entries == 0


def test_lifted_physical_counts_not_just_parity() -> None:
    rng = Random(642)
    ledger = ResourceLedger()
    owner = ledger.register("test-lifted-lucas", "observer-scratch")
    for _ in range(80):
        cut = rng.randrange(4, 9)
        width = rng.randrange(1, cut + 1)
        free, fixed = _random_masks(rng, cut)
        row = rng.randrange(4)
        rows = row, row + rng.randrange(3)
        face = MaskedFace(free, fixed)
        expected = [0] * 6
        for u in range(1 << (cut - 3)):
            if u & ~free != fixed:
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
                expected[p] += _point(words[0], width, p) != _point(words[1], width, p)
        with LedgerReservation(ledger, owner) as scratch:
            result = settled_lucas_defect(
                cut, cut, width, rows, face, scratch, exact_counts=True
            )
        assert result.defect_counts == tuple(expected)
        assert result.parity_mask == sum((v & 1) << p for p, v in enumerate(expected))
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.requires_native
def test_native_carry_prefix_matches_portable(monkeypatch: pytest.MonkeyPatch) -> None:

    if not callable(getattr(native_continuant_module(), "lucas_carry_parity", None)):
        pytest.skip("native Lucas carry module unavailable")
    ledger = ResourceLedger()
    owner = ledger.register("test-native-lucas", "observer-scratch")
    args = (20, 20, 8, (0, 1), MaskedFace((1 << 16) - 1))
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_LUCAS_NATIVE", "0")
    with LedgerReservation(ledger, owner) as scratch:
        expected = settled_lucas_defect(*args, scratch, sector=0)
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_LUCAS_NATIVE", "1")
    with LedgerReservation(ledger, owner) as scratch:
        actual = settled_lucas_defect(*args, scratch, sector=0)
    assert actual.native and not expected.native
    assert actual.parity_mask == expected.parity_mask
    assert actual.work <= 1_000_000
    assert ledger.nodes == ledger.entries == 0


def _literal_joint(
    cut: int, width: int, rows: tuple[int, int], face: MaskedFace, sector: int | None
) -> tuple[int, int | None]:
    count = 0
    first = None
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
        points = range(6) if sector is None else (sector,)
        if any(
            _point(words[0], width, p) != _point(words[1], width, p) for p in points
        ):
            count += 1
            if first is None:
                first = u
    return count, first


def test_joint_gauge_and_minimum_witness_before_suffix_acquisition(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    rng = Random(9124)
    ledger = ResourceLedger()
    owner = ledger.register("test-relative-lucas", "observer-scratch")
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_LUCAS_NATIVE", "0")
    for _ in range(160):
        cut = rng.randrange(4, 13)
        width = rng.randrange(1, cut + 1)
        free = rng.randrange(1 << (cut - 3))
        face = MaskedFace(free, rng.randrange(1 << (cut - 3)) & ~free)
        row = rng.randrange(8)
        rows = (row, row + rng.randrange(4))
        for sector in (None, rng.randrange(6)):
            expected, first = _literal_joint(cut, width, rows, face, sector)
            with LedgerReservation(ledger, owner) as scratch:
                result = settled_lucas_defect(
                    cut,
                    cut,
                    width,
                    rows,
                    face,
                    scratch,
                    sector=sector,
                    exact_counts=True,
                    any_sector=sector is None,
                    minimum_witness=True,
                )
            if sector is None:
                assert result.any_count is not None
                count = result.any_count
            else:
                assert result.defect_counts is not None
                count = result.defect_counts[0]
            assert (count, result.first_witness) == (expected, first)
            assert result.parity_mask == count % 2
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.requires_native
@pytest.mark.parametrize(
    "cut,width,free,selected,joint",
    (
        (20, 18, 14, 13642, 16080),
        (21, 19, 15, 27244, 32189),
        (22, 20, 16, 54647, 64450),
    ),
)
def test_native_scalar_counts_match_donor(
    cut: int,
    width: int,
    free: int,
    selected: int,
    joint: int,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    if not callable(getattr(native_continuant_module(), "lucas_carry_count", None)):
        pytest.skip("native exact carry extension unavailable")
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_LUCAS_NATIVE", "1")
    ledger = ResourceLedger()
    owner = ledger.register("native-scalar-count", "observer-scratch")
    face = MaskedFace((1 << free) - 1)
    for sector, expected in ((0, selected), (None, joint)):
        with LedgerReservation(ledger, owner) as scratch:
            result = settled_lucas_defect(
                cut,
                cut,
                width,
                (0, 1),
                face,
                scratch,
                sector=sector,
                exact_counts=True,
                any_sector=sector is None,
            )
        assert result.native and result.work < 1_000_000
        if sector is None:
            assert result.any_count == expected
        else:
            assert result.defect_counts == (expected,)
    assert ledger.nodes == ledger.entries == 0


def test_public_joint_minimum_and_rollback() -> None:
    ledger = ResourceLedger()
    with Pow5OrderedBlockSource(ledger, reciprocal=True) as source:
        source.row_digits(9, max_bits=100)
        block = source.next_block(1, 100, prefix_limit=1)
        face = MaskedFace(31, 32)
        expected = _literal_joint(9, 5, (0, 1), face, None)
        before = ledger.nodes, ledger.entries
        with patch.object(
            Pow5OrderedBlockSource,
            "checked_segment",
            side_effect=AssertionError("suffix acquisition"),
        ):
            result = block.lucas_projective_defect(
                9,
                5,
                (0, 1),
                face,
                exact_counts=True,
                any_sector=True,
                minimum_witness=True,
            )
            assert (result.any_count, result.first_witness) == expected
            with pytest.raises(BlockContextBudgetExceeded):
                block.lucas_projective_defect(
                    9, 5, (0, 1), face, exact_counts=True, any_sector=True, max_work=50
                )
        assert (ledger.nodes, ledger.entries) == before
    assert ledger.nodes == ledger.entries == 0


def test_symbolic_projective_period_matches_literal_primitive_return() -> None:
    from number_compiler.sequences.antihydra.mahler_cf_lucas_carry import (
        settled_lucas_period,
    )

    for cut in range(4, 10):
        period = 1 << (cut - 3)
        for width in range(1, cut + 1):
            rows: list[tuple[int, ...]] = []
            for i in range(period):
                word = pow(5, i, 1 << cut) * 5**cut // 10 ** (cut - width)
                rows.append(tuple(_point(word, width, p) for p in range(6)))
            want = next(
                1 << j
                for j in range(cut - 2)
                if all(
                    row == rows[(i + (1 << j)) % period] for i, row in enumerate(rows)
                )
            )
            ledger = ResourceLedger()
            result = settled_lucas_period(cut, cut, width, ledger)
            assert result.period == want and result.work <= 1_000_000
            if want > 1:
                _, first = _literal_joint(
                    cut, width, (0, want // 2), MaskedFace(period - 1), None
                )
                assert (
                    result.first_witness == first and result.rejected_shift == want // 2
                )
            else:
                assert result.first_witness is result.rejected_shift is None
            assert ledger.nodes == ledger.entries == 0
            with pytest.raises(BlockContextBudgetExceeded):
                settled_lucas_period(cut, cut, width, ledger, max_work=result.work - 1)
            assert ledger.nodes == ledger.entries == 0


def test_known_pow5_source_keeps_selected_rule90_labels_and_cf_order() -> None:
    from number_compiler.arithmetic.automata.lucas_rank import iter_lucas_fermat_indices
    from number_compiler.arithmetic.fields.dyadic_unit_phase import DyadicUnitPhase
    from number_compiler.sequences.antihydra.mahler_cf_dyadic_inlet import (
        SettledPow5Inlet,
    )

    face = MaskedFace(5)
    labels = tuple(iter_lucas_fermat_indices(face, offset=1, max_indices=2))
    assert labels == (1, 3)
    source = SettledPow5Inlet(11, 8)
    assert source.unit == DyadicUnitPhase.from_exponent(5, 3, 8).multiplier
    ledger = ResourceLedger()
    owner = ledger.register("test-forward-phase", "observer-scratch")
    with LedgerReservation(ledger, owner) as scratch:
        result = source.lucas_projective_defect(4, (0, 1), face, scratch, max_work=4096)
    assert result.parity_mask == literal_projective_mask(8, 4, (0, 1), face)
    assert 0 < result.work <= 4096
    assert ledger.nodes == ledger.entries == 0
