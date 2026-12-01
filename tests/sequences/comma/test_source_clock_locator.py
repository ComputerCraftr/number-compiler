"""Source-bound factored clock at the first Comma cycle wrap."""

from __future__ import annotations

from collections.abc import Callable, Iterable

import pytest

from number_compiler.sequences.comma.boundary_quotient import AffineWeight
from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm
from number_compiler.sequences.comma.source_clock_locator import source_clock_at_entry
from number_compiler.sequences.comma.source_cycle_candidate import SourceCycleRow
from number_compiler.sequences.comma.source_cycle_store import _IndexedSourceCycle
from number_compiler.sequences.comma.source_descriptor_candidate import Position, Recipe
from number_compiler.sequences.comma.source_sector_candidate import EntrySector


def _run(
    term: RankFreeCommaTerm,
    *,
    rounds_override: Callable[[SourceCycleRow, Position], Iterable[Recipe]]
    | None = None,
) -> tuple[AffineWeight, int, EntrySector]:
    term.require_certified_public_prefix()
    assert term._store is not None and term._lease is not None
    lease = term._lease
    indexed = term._store._require(lease)
    assert isinstance(indexed, _IndexedSourceCycle)

    def prefix(index: int) -> int:
        lease.require_active()
        return indexed._cut_prefix(index, None, term._charge, term._charge_bits)

    def prelude(number: int, source: Position) -> Recipe:
        lease.require_active()
        return indexed._round((5 + number, source), term._charge)

    def rounds(row: SourceCycleRow, source: Position) -> Iterable[Recipe]:
        lease.require_active()
        if rounds_override is not None:
            return rounds_override(row, source)
        return indexed._rounds_for(row, source, term._charge)

    result = source_clock_at_entry(
        prefix_cut=prefix,
        prelude=prelude,
        cycle=lambda: indexed._load_cycle(term._charge),
        rounds_for=rounds,
        charge_work=term._charge,
        charge_bits=term._charge_bits,
    )
    lease.require_active()
    return result


def test_first_wrap_clock_is_bound_to_source_and_avoids_endpoint_creation(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.comma.source_sector_candidate import SignedSourceCut

    def forbidden(*_args: object, **_kwargs: object) -> int:
        pytest.fail("factored source clock materialized a decimal endpoint")

    monkeypatch.setattr(SignedSourceCut, "value", forbidden)
    term = RankFreeCommaTerm(1, shared_cache=False)
    try:
        weight, exponent, sector = _run(term)
        assert exponent == 929
        assert (sector.leading, sector.delta, sector.offset, sector.phase) == (
            1,
            0,
            3,
            5,
        )
        assert term._value is None
        assert weight.denominator.bit_length() > 3000
        # Derive an independent literal index from the known 924-decade
        # affine relation for source 100003; expansion is test-only.
        independent_offset = int(
            "1979473866055126582490869807914269403183797664960664003253681023089478065661699520586231002879574454020264635322740273079793491323372710848427008337364275287528877881390767416640934652385990311423340183262429818222720332517149548053535195920790554647047160136717295200510875466456107861712338060859611019930674139275697840943388040211395832526822041289666108056942655554391039653740018548581626232950477639085911435071837932470531290834212481070393763861360959939840576078885023485419980056332438287955560919479459460529184676079269610642460734199038675571271176681898289508407728085365848590282045490706590644004791642389654115621314247016253704386437863375513008097441036889379246141053744742916985578315069182167284366812645114551621432297132973195633039668152867042631907097611548401064603055166119572120442326590708539406238937874643148122552657036763928461533894509114408033838888548122316359153927964356666685125650953898"
        )
        assert weight.evaluate(exponent) == independent_offset
    finally:
        term.close()


def test_source_clock_rejects_truncated_rounds() -> None:
    term = RankFreeCommaTerm(1, shared_cache=False)
    try:
        with pytest.raises(ValueError, match="too few rounds"):
            _run(term, rounds_override=lambda _row, _source: ())
    finally:
        term.close()


def test_source_clock_respects_source_work_budget() -> None:
    term = RankFreeCommaTerm(1, max_work=10, shared_cache=False)
    try:
        with pytest.raises((ValueError, RuntimeError)):
            _run(term)
    finally:
        term.close()
