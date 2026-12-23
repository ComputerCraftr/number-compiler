"""Exact counts from independent full fixed-width decimal matrix products."""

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

pytestmark = [
    pytest.mark.requires_native,
    pytest.mark.skipif(
        getattr(native_continuant_module(), "LUCAS_SEPARATOR_LANES", 0) != 64,
        reason="native 64-lane arithmetic separator unavailable",
    ),
]


@pytest.mark.parametrize(
    ("cut", "width", "expected"),
    [
        (23, 21, (109315, 109173, 109150, 108997, 109191, 109090)),
        (24, 23, (218328, 218547, 218325, 218411, 218481, 218617)),
        (25, 25, (437358, 436717, 437124, 436850, 436696, 436963)),
        (26, 24, (873831, 874263, 873780, 873715, 873558, 873270)),
    ],
)
def test_chart_count_in_every_sector(
    cut: int, width: int, expected: tuple[int, ...], monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_LUCAS_NATIVE", "1")
    ledger = ResourceLedger()
    owner = ledger.register("separator-test", "observer-scratch")
    face = MaskedFace((1 << (cut - 6)) - 1)
    for i, want in enumerate(expected):
        with LedgerReservation(ledger, owner) as scratch:
            actual = settled_lucas_defect(
                cut, cut, width, (0, 1), face, scratch, sector=i, exact_counts=True
            )
        assert actual.native and actual.work <= 1_000_000
        assert actual.separator_lanes == 1 << (cut - 6)
        assert actual.defect_counts == (want,) and actual.parity_mask == want % 2
        with (
            LedgerReservation(ledger, owner) as scratch,
            pytest.raises(BlockContextBudgetExceeded),
        ):
            settled_lucas_defect(
                cut,
                cut,
                width,
                (0, 1),
                face,
                scratch,
                sector=i,
                exact_counts=True,
                max_work=actual.work - 1,
            )
    assert ledger.nodes == ledger.entries == 0


def test_live_wide_carry_excludes_suffix_acquisition(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_LUCAS_NATIVE", "1")
    ledger = ResourceLedger()

    def forbidden(*args: object, **kwargs: object) -> None:
        raise AssertionError("opened suffix")

    with Pow5OrderedBlockSource(ledger, reciprocal=True) as source:
        source.row_digits(25, max_bits=300)
        block = source.next_block(1, 100, prefix_limit=1)
        before = ledger.nodes, ledger.entries
        monkeypatch.setattr(Pow5OrderedBlockSource, "checked_segment", forbidden)
        result = block.lucas_projective_defect(
            26, 24, (0, 1), MaskedFace((1 << 20) - 1), sector=0, exact_counts=True
        )
        assert result.defect_counts == (873831,) and result.separator_joins == 16384
        assert before == (ledger.nodes, ledger.entries)
    assert ledger.nodes == ledger.entries == 0
