"""Check physical band ownership separately from synthetic carry returns."""

from random import Random

import pytest

from number_compiler.sequences.comma.cycle_entry_readout import (
    CycleEntryCut,
    ScaledEntryOffset,
)
from number_compiler.sequences.comma.packed_entry_band import (
    PackedEntryBand,
    fixed_motif_carry,
)
from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm
from tests.support.private_attributes import (
    private_test_attribute,
    set_private_test_attribute,
)

_RADIX = 10_000


def literal_lanes(transfers: list[int], incoming: int) -> tuple[int, tuple[int, ...]]:
    digits: list[int] = []
    for transfer in transfers:
        incoming, output = divmod(transfer + incoming, _RADIX)
        digits.append(output)
    return incoming, tuple(digits)


@pytest.mark.parametrize(("inlet", "word"), ((45, (9999,) * 4), (46, (0,) * 4)))
def test_signed_seam_changes_all_four_lanes(inlet: int, word: tuple[int, ...]) -> None:
    digits = [46 * 9999] * 4
    transfer = 46 * (10**16 - 1)
    assert divmod(transfer + inlet, 10**16) == (
        inlet,
        sum(n * _RADIX**i for i, n in enumerate(word)),
    )
    assert literal_lanes(digits, inlet) == (inlet, word)
    assert fixed_motif_carry(transfer, 10**16, inlet, -220, 220) == inlet


def test_closed_motif_matches_ordered_literal_passes() -> None:
    rng = Random(264)
    for _ in range(500):
        transfers = [
            rng.randrange(71) * (rng.randrange(_RADIX) - rng.randrange(_RADIX))
            for _ in range(rng.randrange(1, 8))
        ]
        inlet = rng.randrange(-220, 221)
        transfer = sum(part * _RADIX**i for i, part in enumerate(transfers))
        fixed = fixed_motif_carry(transfer, _RADIX ** len(transfers), inlet, -220, 220)
        assert fixed is not None
        first, _ = literal_lanes(transfers, inlet)
        second, _ = literal_lanes(transfers, first)
        assert second == fixed
        expected = literal_lanes(transfers, fixed)
        assert expected[0] == fixed
        for _ in range(5):
            actual = literal_lanes(transfers, second)
            assert actual == expected
            second = actual[0]
    assert fixed_motif_carry(0, _RADIX, 221, -220, 220) is None
    assert fixed_motif_carry(221 * _RADIX, _RADIX, 0, -220, 220) is None
    assert fixed_motif_carry(0, _RADIX, 0, -_RADIX, _RADIX) is None


def test_entry_band_requires_one_source_and_unchanged_phase_and_seam() -> None:
    offset = ScaledEntryOffset(7, 900, -41)
    owner = RankFreeCommaTerm.from_cycle_entry(1, offset)
    foreign = RankFreeCommaTerm.from_cycle_entry(1, ScaledEntryOffset(7, 900, -40))
    assert owner is not None and foreign is not None
    try:
        assert owner.digit(16) == 9
        band = private_test_attribute(owner, "_entry_band")
        assert isinstance(band, PackedEntryBand) and band.carry == -1
        issue = private_test_attribute(foreign, "_issued_entry_band")
        assert callable(issue)
        with pytest.raises(PermissionError, match="foreign Entry source"):
            issue(band.source)
        set_private_test_attribute(foreign, "_entry_band", band)
        with pytest.raises(PermissionError, match="foreign Entry source"):
            foreign.digit(16)
        for component, field in (
            (band.source.sector, "phase"),
            (band.source, "exponent"),
            (offset, "collar"),
        ):
            original = getattr(component, field)
            object.__setattr__(component, field, original + 1)
            try:
                with pytest.raises(PermissionError, match="source binding"):
                    owner.digit(32)
            finally:
                object.__setattr__(component, field, original)
        assert owner.digit(32) == 9
    finally:
        owner.close()
        foreign.close()


def test_unavailable_band_reservation_keeps_exact_word_path() -> None:
    owner = RankFreeCommaTerm.from_cycle_entry(0, ScaledEntryOffset(0, 0, 23))
    assert owner is not None
    try:
        owner.ledger.max_cache_entries = owner.ledger.entries
        value = 10**929 + 3 + 2 * 460 + 31 + 41 + 51
        assert owner.read_digit_band(0, 16) == tuple(map(int, str(value)[-16:][::-1]))
        assert private_test_attribute(owner, "_entry_band") is None
        assert "comma_decimal_entry_band_builds" not in owner.ledger.counters
    finally:
        owner.close()


@pytest.mark.parametrize("cycles", (1, 2))
def test_later_entry_reuses_signed_action_across_physical_seams(
    cycles: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    owner = RankFreeCommaTerm.from_cycle_entry(
        cycles, ScaledEntryOffset(7, 900, -41), shared_cache=False
    )
    assert owner is not None
    try:
        cut = private_test_attribute(owner, "_decimal_cut")
        assert isinstance(cut, CycleEntryCut)
        # Independently expand this bounded example before forbidding word and
        # endpoint paths; the source supplies the checked phase correction.
        value = 10**cut.exponent + 46 * (7 * 10**900 - 41) + cut.beta

        def forbidden(*_args: object, **_kwargs: object) -> None:
            pytest.fail("certified Entry band opened its word or endpoint path")

        monkeypatch.setattr(CycleEntryCut, "packed_value", forbidden)
        monkeypatch.setattr(RankFreeCommaTerm, "resolve_index", forbidden)
        for start in (0, 8, 16, 880, 892, 900, cut.exponent - 8):
            expected = tuple((value // 10 ** (start + i)) % 10 for i in range(16))
            assert owner.read_digit_band(start, 16) == expected
        assert owner.ledger.counters["comma_decimal_entry_band_builds"] == 1
        assert owner.ledger.counters["comma_decimal_entry_band_reads"] == 7
    finally:
        owner.close()
