"""Strict RUP subset acceptance and fail-closed mutation controls."""

from pathlib import Path

import pytest

from devtools.verification.rup_lrat import verify


def _inputs(tmp_path: Path, cnf: str, proof: str) -> tuple[Path, Path]:
    source, certificate = tmp_path / "source.cnf", tmp_path / "proof.lrat"
    source.write_text(cnf, encoding="ascii")
    certificate.write_text(proof, encoding="ascii")
    return source, certificate


def test_empty_clause_requires_a_real_rup_conflict(tmp_path: Path) -> None:
    source, certificate = _inputs(tmp_path, "p cnf 1 2\n1 0\n-1 0\n", "3 0 1 2 0\n")
    assert verify(source, certificate) == (1, 2, 1)
    certificate.write_text("3 0 1 0\n", encoding="ascii")
    with pytest.raises(ValueError, match="did not derive a conflict"):
        verify(source, certificate)


@pytest.mark.parametrize(
    "proof",
    (
        "3 0 -1 2 0\n",  # RAT hint is unsupported.
        "3 d 1 0\n",  # Deletion is unsupported.
        "4 0 1 2 0\n",  # Nonconsecutive addition.
        "3 0 1 99 0\n",  # Forward/nonexistent reference.
        "3 0 1 2 1 0\n",  # Hints after conflict.
        "3 0 0\n",  # Empty clause without conflict.
        "3 1 -1 0 1 2 0\n",  # Tautological conclusion.
        "3 0 1 2 0\n4 0 1 2 0\n",  # Additions after empty.
        "3 0 1 2\n",  # Missing terminator.
        "3 0 01 2 0\n",  # Noncanonical integer.
    ),
)
def test_unsupported_or_corrupted_proof_fails_closed(
    tmp_path: Path, proof: str
) -> None:
    source, certificate = _inputs(tmp_path, "p cnf 1 2\n1 0\n-1 0\n", proof)
    with pytest.raises(ValueError):
        verify(source, certificate)


@pytest.mark.parametrize(
    "cnf",
    (
        "p cnf 1 3\n1 0\n-1 0\n",  # Wrong clause count.
        "p cnf 1 2\n2 0\n-1 0\n",  # Out of range.
        "p cnf 1 2\n1 1 0\n-1 0\n",  # Duplicate literal.
        "p cnf 1 2\n1 -1 0\n-1 0\n",  # Tautological clause.
        "p cnf 1 2\n1 0 0\n-1 0\n",  # Extra terminator.
    ),
)
def test_corrupted_cnf_fails_closed(tmp_path: Path, cnf: str) -> None:
    source, certificate = _inputs(tmp_path, cnf, "3 0 1 2 0\n")
    with pytest.raises(ValueError):
        verify(source, certificate)


def test_distinct_long_clause_and_input_limit(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from devtools.verification import rup_lrat

    wide = " ".join(map(str, range(1, 20001)))
    source, proof = _inputs(
        tmp_path, f"p cnf 20000 3\n{wide} 0\n1 0\n-1 0\n", "4 0 2 3 0\n"
    )
    assert verify(source, proof) == (20000, 3, 1)
    monkeypatch.setattr(rup_lrat, "_MAX_BYTES", source.stat().st_size - 1)
    with pytest.raises(ValueError, match="oversized"):
        verify(source, proof)
