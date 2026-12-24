"""Check concrete HOL data against pinned RUP bytes, not source semantics."""

import hashlib
import re
from dataclasses import replace
from pathlib import Path

import pytest

from devtools.verification.rail_rup_block_projection import project
from devtools.verification.rail_rup_block_projection import render as render_projection
from devtools.verification.rail_rup_import import parse, render, verify_snapshot
from devtools.verification.rup_lrat import verify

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
            37,
            188,
            "rail_rup_37_blocks",
            "6fda822fe9469715102466dcfaa050082e347bb5164e1d97820b3a02547f68a9",
            "eef6e805300f29ec794d16461bc44f0e5366c9d0d721e5c2bee21564c3171d3d",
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
    assert theory.read_text(encoding="ascii") == render(
        imported, seed, cut, clauses_per_row=4 if seed == 37 else 1
    )
    projected = render_projection(imported, seed, cut)
    for suffix in ("blocks", "small_db", "small_proof"):
        assert f"definition rail_{seed}_{cut}_{suffix}" in projected
    with pytest.raises(ValueError, match="unsupported fixture"):
        render_projection(imported, seed, -1)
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


def test_block_projection_matches_original_and_rejects_forward_hint(
    tmp_path: Path,
) -> None:
    cnf = (_FIXTURE / "seed37-cut188-cover-return.cnf").read_bytes()
    proof = (_FIXTURE / "seed37-cut188-cover-return.lrat").read_bytes()
    data = parse(cnf, proof)
    blocks, lines = project(data)
    assert tuple(clause for _, group in blocks for clause in group) == data.clauses
    used = sorted(
        {h for _, hints in data.lines for h in hints if h <= len(data.clauses)}
    )
    compact = [clause for keep, group in blocks if keep for clause in group]
    assert compact == [data.clauses[index - 1] for index in used]
    for prior, ((target, hints), (new_target, new_hints)) in enumerate(
        zip(data.lines, lines, strict=True)
    ):
        assert target == new_target
        assert new_hints == tuple(
            used.index(h) + 1
            if h <= len(data.clauses)
            else len(used) + h - len(data.clauses)
            for h in hints
        )
        assert all(h <= len(compact) + prior for h in new_hints)

    def signed(clause: tuple[tuple[int, bool], ...]) -> list[int]:
        return [variable if positive else -variable for variable, positive in clause]

    projected_cnf = tmp_path / "projected.cnf"
    projected_lrat = tmp_path / "projected.lrat"
    projected_cnf.write_text(
        f"p cnf {data.variables} {len(compact)}\n"
        + "".join(
            " ".join(map(str, (*signed(clause), 0))) + "\n" for clause in compact
        ),
        encoding="ascii",
    )
    projected_lrat.write_text(
        "".join(
            " ".join(map(str, (len(compact) + i, *signed(target), 0, *hints, 0))) + "\n"
            for i, (target, hints) in enumerate(lines, 1)
        ),
        encoding="ascii",
    )
    assert verify(projected_cnf, projected_lrat) == (
        data.variables,
        len(compact),
        len(lines),
    )
    generated = (
        _ROOT
        / "proofs/isabelle/shared/arithmetic/rail_rup_37_blocks/Rail_RUP_37_188_Projection.thy"
    )
    assert generated.read_text(encoding="ascii") == render_projection(data, 37, 188)
    bad = replace(
        data, lines=((data.lines[0][0], (len(data.clauses) + 1,)), *data.lines[1:])
    )
    with pytest.raises(ValueError, match="unmapped or forward"):
        project(bad)
