"""A source-bound local carry miter, not a Seed37 orbit proof."""

from hashlib import sha256
from pathlib import Path

import pytest

from devtools.verification import seed37_local_rup
from devtools.verification.rail_joint_invariant import rail_row
from devtools.verification.rup_lrat import verify


def test_generator_reproduces_checked_local_miter(tmp_path: Path) -> None:
    cnf, proof = seed37_local_rup.generate(tmp_path)
    assert verify(cnf, proof) == (47, 2207, 1113)
    assert sha256(cnf.read_bytes()).hexdigest() == (
        "7e55688a713b53cb8aba060c526e1ead5847fc05605e400760463857a70f1bcc"
    )
    assert sha256(proof.read_bytes()).hexdigest() == (
        "c181d3ae8586a5aac208e9be4ceaf68f0793130992d569535634e8fe073d0723"
    )


def test_generator_rejects_source_rule_mutation(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    original = rail_row

    def corrupt(row: bytes, right: bool, inlet: int) -> bytes:
        result = bytearray(original(row, right, inlet))
        if sum(digit != 0 for digit in row) >= 3:
            result[2] ^= 1
        return bytes(result)

    monkeypatch.setattr(seed37_local_rup, "rail_row", corrupt)
    with pytest.raises(ValueError, match="source carry differs"):
        seed37_local_rup.generate(tmp_path)
    assert not list(tmp_path.iterdir())
