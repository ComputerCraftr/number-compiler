"""Executable source producer and compact return-inclusion miter controls."""

from dataclasses import replace
from pathlib import Path

import pytest

from devtools.verification.rail_cycle_rup import build_return_rup, generate
from devtools.verification.rail_joint_invariant import FIXTURES, scan_fixture
from devtools.verification.rail_overlap import compose_rail_cover_return
from devtools.verification.rup_lrat import verify


@pytest.mark.parametrize(
    "seed,period,anchor_words,peak,counts",
    [(12, 576, 37, 32, (315, 586, 22)), (37, 1152, 44, 38, (336, 959, 36))],
)
def test_source_return_relation(
    tmp_path: Path,
    seed: int,
    period: int,
    anchor_words: int,
    peak: int,
    counts: tuple[int, int, int],
) -> None:
    result = generate(seed, tmp_path)
    assert result["period"] == period
    assert result["anchor_words"] == anchor_words
    assert result["peak_bucket"] == peak
    assert result["checker"] == counts


def test_wrong_source_return_and_proof_fail_closed(tmp_path: Path) -> None:
    fixture = next(f for f in FIXTURES if (f.seed, f.rail, f.cut) == (12, "far", 108))
    closure = compose_rail_cover_return(fixture, scan_fixture(fixture), 5)
    with pytest.raises(ValueError, match="missing source"):
        build_return_rup(
            replace(closure, entry=(), anchor=(), image=()), tmp_path, "empty"
        )
    with pytest.raises(ValueError, match="prefix does not return"):
        build_return_rup(
            replace(closure, prefix_end=closure.prefix_end + b"\x00"),
            tmp_path,
            "bad-prefix",
        )
    with pytest.raises(ValueError, match="escapes its anchor"):
        build_return_rup(
            replace(closure, anchor=(frozenset(), *closure.anchor[1:])),
            tmp_path,
            "bad-cover",
        )
    assert not list(tmp_path.iterdir())
    build_return_rup(closure, tmp_path, "good")
    proof = tmp_path / "good.lrat"
    lines = proof.read_text(encoding="ascii").splitlines()
    words = lines[0].split()
    words[words.index("0") + 1] = "-1"
    lines[0] = " ".join(words)
    proof.write_text("\n".join(lines) + "\n", encoding="ascii")
    with pytest.raises(ValueError):
        verify(tmp_path / "good.cnf", proof)
