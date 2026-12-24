"""Check the concrete HOL data matches pinned RUP artifact bytes, not source semantics."""

import hashlib
from pathlib import Path

from devtools.verification.rail_rup_import import parse, render, verify_snapshot

_ROOT = Path(__file__).resolve().parents[3]
_FIXTURE = Path(__file__).with_name("rail_rup_fixtures")


def test_pilot_import_matches_pinned_cnf_and_lrat() -> None:
    cnf = (_FIXTURE / "seed196-cut151-cover-return.cnf").read_bytes()
    proof = (_FIXTURE / "seed196-cut151-cover-return.lrat").read_bytes()
    assert hashlib.sha256(cnf).hexdigest() == (
        "e2072cdf6dfd9f0608cd85a88bd9e2f5919e978c336a2c849108067cced06ab1"
    )
    assert hashlib.sha256(proof).hexdigest() == (
        "6e9a51ccdd47844eb78b3ebcbd2c407f28c15777b98d88106cc94f6b672e79e2"
    )
    imported = parse(cnf, proof)
    assert verify_snapshot(cnf, proof) == (
        imported.variables,
        len(imported.clauses),
        len(imported.lines),
    )
    theory = (
        _ROOT / "proofs/isabelle/shared/arithmetic/rail_rup_pilot/Rail_RUP_196_151.thy"
    )
    assert theory.read_text(encoding="ascii") == render(imported, 196, 151)
