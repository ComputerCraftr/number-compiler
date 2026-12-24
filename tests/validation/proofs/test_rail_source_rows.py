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

    monkeypatch.setattr(rail_source_rows, "reconstruct", reconstruct)
    monkeypatch.setattr(rail_source_rows, "_boundary_cnf", lambda source: b"expected")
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
