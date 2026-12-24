"""Check concrete HOL data against pinned RUP bytes, not source semantics."""

import hashlib
import re
from dataclasses import replace
from pathlib import Path

import pytest

from devtools.verification.rail_rup_block_projection import project, render_check
from devtools.verification.rail_rup_block_projection import render as render_projection
from devtools.verification.rail_rup_import import Clause, parse, render, verify_snapshot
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
            12,
            108,
            "rail_rup_12_108_blocks",
            "2f8adfb8e9ca1917603cd1eefea69a10b75f72be1838a997fce25f1e101bc68c",
            "f2df2e31bcf52882627f5ea250b838cde264fef7184752bcf70217eb28080269",
        ),
        (
            97,
            158,
            "rail_rup_97_158_blocks",
            "a4f8e5f9d007e4490ed521d60ba23acfaff761ab2d7c567acbb8a69087862fed",
            "2098ef0d3d5e93d9180d9ef13f8075789a0a194b86579fae1dc7459b723fb4cb",
        ),
        (
            196,
            152,
            "rail_rup_196_152_blocks",
            "feff74726d897f7e380895ccc1ba0ccc9601dd79757c1537f428777d016a34ce",
            "123c230e46f9ceccdcb722eb17ec2bfd5336629d86921e7fe841b7f0fd5018cb",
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
        imported, seed, cut, clauses_per_row=4 if directory.endswith("blocks") else 1
    )
    if directory.endswith("blocks"):
        projected = render_projection(imported, seed, cut)
        prefix = f"rail_{seed}_{cut}"
        owner = theory.read_text(encoding="ascii")
        assert f"definition {prefix}_blocks" in owner
        assert f"{prefix}_db = concat (map snd {prefix}_blocks)" in owner
        assert f"definition {prefix}_blocks" not in projected
        assert f"{prefix}_small_db = rup_selected_blocks {prefix}_blocks" in projected
        assert f"definition {prefix}_small_proof" in projected
    else:
        with pytest.raises(ValueError, match="no ordered block session"):
            render_projection(imported, seed, cut)
    with pytest.raises(ValueError, match="unsupported fixture"):
        render_projection(imported, seed, -1)
    if (seed, cut) == (97, 157):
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


@pytest.mark.parametrize(
    ("seed", "cut", "directory"),
    [
        (37, 188, "rail_rup_37_blocks"),
        (12, 108, "rail_rup_12_108_blocks"),
        (97, 158, "rail_rup_97_158_blocks"),
        (196, 152, "rail_rup_196_152_blocks"),
    ],
)
def test_block_projection_matches_original_and_rejects_forward_hint(
    tmp_path: Path, seed: int, cut: int, directory: str
) -> None:
    stem = f"seed{seed}-cut{cut}-cover-return"
    cnf = (_FIXTURE / f"{stem}.cnf").read_bytes()
    proof = (_FIXTURE / f"{stem}.lrat").read_bytes()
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

    def original_bytes(groups: list[tuple[bool, list[Clause]]]) -> bytes:
        rows = [f"p cnf {data.variables} {len(data.clauses)}"]
        rows.extend(
            " ".join(map(str, (*signed(clause), 0)))
            for _, group in groups
            for clause in group
        )
        return ("\n".join(rows) + "\n").encode("ascii")

    assert original_bytes(blocks) == cnf
    assert original_bytes(blocks[1:]) != cnf
    assert original_bytes([blocks[0], *blocks]) != cnf
    assert original_bytes(list(reversed(blocks))) != cnf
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
    theory_dir = _ROOT / "proofs/isabelle/shared/arithmetic" / directory
    generated = theory_dir / f"Rail_RUP_{seed}_{cut}_Projection.thy"
    assert generated.read_text(encoding="ascii") == render_projection(data, seed, cut)
    checked = theory_dir / f"Rail_RUP_{seed}_{cut}_Blocked.thy"
    assert checked.read_text(encoding="ascii") == render_check(seed, cut)
    bad = replace(
        data, lines=((data.lines[0][0], (len(data.clauses) + 1,)), *data.lines[1:])
    )
    with pytest.raises(ValueError, match="unmapped or forward"):
        project(bad)
