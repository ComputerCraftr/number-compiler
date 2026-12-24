"""Reproduce historical local RUP files from tracked source without an archive."""

from collections.abc import Callable
from hashlib import sha256
from pathlib import Path

import pytest

from devtools.verification import fractional_rup_repeating, fractional_rup_stencil
from devtools.verification.rup_lrat import verify


@pytest.mark.parametrize(
    "generator,stem,counts,cnf_hash,proof_hash",
    (
        (
            fractional_rup_stencil.main,
            "stencil",
            (70, 1632, 1111),
            "2c288ee37fd9f5563d415dc5b02335b2330abefa0b8b5cd18b9caaee8993ded0",
            "f5ff3c17992479af619aa7df390930cb61a591022fbc755d4f24998e08960f4a",
        ),
        (
            fractional_rup_repeating.main,
            "one_seventh",
            (1620, 23059, 1),
            "2773ddf4c0fc8eadd5c844af119bb716d23fb4c037cc736bb4602567a0970552",
            "981bef914c71e58bde40875fd2e0fd81862a3e99579e37f16f7bc8c1d9d7497f",
        ),
    ),
)
def test_historical_fractional_rup(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    generator: Callable[[], None],
    stem: str,
    counts: tuple[int, int, int],
    cnf_hash: str,
    proof_hash: str,
) -> None:
    monkeypatch.setattr("sys.argv", ["generator", str(tmp_path)])
    generator()
    cnf, proof = tmp_path / f"{stem}.cnf", tmp_path / f"{stem}.lrat"
    assert sha256(cnf.read_bytes()).hexdigest() == cnf_hash
    assert sha256(proof.read_bytes()).hexdigest() == proof_hash
    assert verify(cnf, proof) == counts
