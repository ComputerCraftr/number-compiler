"""The executable source table is development data, not physical authority."""

from hashlib import sha256

import pytest

from devtools.verification import rail_source_rows
from devtools.verification.rail_cycle_source_verify import SourceBoundary


def test_source_rows_bind_exact_cnf_and_keep_injective_order(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    a, b, c = bytes((1, 2)), bytes((1, 3)), bytes((8,))
    fixture = SourceBoundary(
        (frozenset((b, a)),),
        (frozenset((c, a, b)),),
        (frozenset((c,)),),
        bytes((4, 5)),
        bytes((4, 5)),
        384,
        3,
        768,
    )
    seen: list[tuple[int, int | None]] = []

    def reconstruct(seed: int, *, cut: int | None = None) -> SourceBoundary:
        seen.append((seed, cut))
        return fixture

    def encode(source: SourceBoundary) -> bytes:
        assert source is fixture
        return b"expected"

    monkeypatch.setattr(rail_source_rows, "reconstruct", reconstruct)
    monkeypatch.setattr(rail_source_rows, "_boundary_cnf", encode)
    result = rail_source_rows.source_rows(196, 151, b"expected")
    words = result["words"]
    rows = result["rows"]
    assert words == [[1, 2], [1, 3], [4, 5], [8]]
    assert rows == [[[0, 1], [0, 1, 3]], [[3], [0, 1, 3]], [[2], [2]]]
    assert result["cnf_sha256"] == sha256(b"expected").hexdigest()
    assert seen == [(196, 151)]
    with pytest.raises(ValueError, match="source CNF mismatch"):
        rail_source_rows.source_rows(196, 151, b"different")
    with pytest.raises(ValueError, match="unsupported"):
        rail_source_rows.source_rows(196, 999, b"expected")


@pytest.mark.parametrize(
    ("seed", "cut"),
    [(12, 108), (37, 188), (97, 157), (97, 158), (196, 151), (196, 152)],
)
def test_source_data_matches_pinned_cnf_and_guarded_renderer(
    seed: int, cut: int
) -> None:
    from copy import deepcopy
    from dataclasses import replace
    from pathlib import Path

    from devtools.verification.rail_rup_import import parse
    from devtools.verification.rail_source_hol import render_source, render_source_check

    root = Path(__file__).resolve().parents[3]
    fixtures = Path(__file__).with_name("rail_rup_fixtures")
    stem = f"seed{seed}-cut{cut}-cover-return"
    cnf = (fixtures / f"{stem}.cnf").read_bytes()
    proof = (fixtures / f"{stem}.lrat").read_bytes()
    imported = parse(cnf, proof)
    source = rail_source_rows.source_rows(seed, cut, cnf)
    result = render_source(source, imported)
    directory = (
        root / "proofs/isabelle/shared/arithmetic" / f"rail_rup_{seed}_{cut}_source"
    )
    theory = directory / f"Rail_RUP_{seed}_{cut}_Source_Data.thy"
    assert theory.read_text(encoding="ascii") == result
    if (seed, cut) != (196, 151):
        checked = directory / f"Rail_RUP_{seed}_{cut}_Source.thy"
        assert checked.read_text(encoding="ascii") == render_source_check(seed, cut)
    assert len(source["words"]) == len({tuple(w) for w in source["words"]})
    changed = deepcopy(source)
    changed["rows"][-1][1] = []
    with pytest.raises(ValueError, match="regenerate the pinned CNF"):
        render_source(changed, imported)
    first = imported.clauses[0][0]
    bad = replace(
        imported, clauses=(((first[0], not first[1]),), *imported.clauses[1:])
    )
    with pytest.raises(ValueError, match="regenerate the pinned CNF"):
        render_source(source, bad)
    for clauses in (
        imported.clauses[:255],
        (((2, first[1]),), *imported.clauses[1:]),
        ((first, (2, True)), *imported.clauses[1:]),
    ):
        with pytest.raises(ValueError, match="invalid source commitment units"):
            render_source(source, replace(imported, clauses=clauses))
