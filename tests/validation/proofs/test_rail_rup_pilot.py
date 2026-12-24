"""Check concrete HOL data against pinned RUP bytes, not source semantics."""

import hashlib
import re
from pathlib import Path

import pytest

from devtools.verification.rail_rup_import import parse, render, verify_snapshot

_ROOT = Path(__file__).resolve().parents[3]
_FIXTURE = Path(__file__).with_name("rail_rup_fixtures")


@pytest.mark.parametrize(
    ("seed", "cut", "directory", "cnf_digest", "proof_digest"),
    [
        (
            196,
            151,
            "rail_rup_pilot",
            "e2072cdf6dfd9f0608cd85a88bd9e2f5919e978c336a2c849108067cced06ab1",
            "6e9a51ccdd47844eb78b3ebcbd2c407f28c15777b98d88106cc94f6b672e79e2",
        ),
        (
            97,
            157,
            "rail_rup_97_compact",
            "3b403ca1090d5bff11855a1382e94832688181198c94e11326a3d6640f62d2f8",
            "29c9ca10543f2d236880b08ee88cf7195fb061af84ba5cb77a1403c4cc35e1da",
        ),
    ],
)
def test_pilot_import_matches_pinned_cnf_and_lrat(
    seed: int, cut: int, directory: str, cnf_digest: str, proof_digest: str
) -> None:
    stem = f"seed{seed}-cut{cut}-cover-return"
    cnf = (_FIXTURE / f"{stem}.cnf").read_bytes()
    proof = (_FIXTURE / f"{stem}.lrat").read_bytes()
    assert hashlib.sha256(cnf).hexdigest() == cnf_digest
    assert hashlib.sha256(proof).hexdigest() == proof_digest
    imported = parse(cnf, proof)
    assert verify_snapshot(cnf, proof) == (
        imported.variables,
        len(imported.clauses),
        len(imported.lines),
    )
    theory_dir = _ROOT / "proofs/isabelle/shared/arithmetic" / directory
    theory = theory_dir / f"Rail_RUP_{seed}_{cut}.thy"
    assert theory.read_text(encoding="ascii") == render(imported, seed, cut)
    if seed == 97:
        pilot = (theory_dir / "Rail_RUP_97_157_Compact.thy").read_text(encoding="ascii")
        match = re.search(r"rail_97_157_used = \[([0-9,]+)\]", pilot)
        assert match is not None
        actual = [int(item) for item in match.group(1).split(",")]
        expected = sorted(
            {
                hint
                for _, hints in imported.lines
                for hint in hints
                if hint <= len(imported.clauses)
            }
        )
        assert actual == expected
