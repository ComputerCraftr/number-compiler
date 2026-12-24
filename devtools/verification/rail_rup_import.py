"""Strict retained RUP-to-HOL data importer; never grants physical authority.

Fresh-source mode compares exact bytes with an independently reconstructed
source miter before checking the proof. Retained reports are diagnostic and
are not independently authenticated. Parsing, Python receipts, and generated
definitions are not Isabelle theorems.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import tempfile
from dataclasses import dataclass
from pathlib import Path

from devtools.runs import run_reported

Lit = tuple[int, bool]
Clause = tuple[Lit, ...]
Line = tuple[Clause, tuple[int, ...]]
_INTEGER = re.compile(r"(?:0|-?[1-9][0-9]*)\Z")
_MAX_BYTES = 16_000_000
_MAX_VARIABLES = 100_000
_MAX_CLAUSES = 500_000
_MAX_STEPS = 500_000
_FIXTURES = {
    (12, 108): 576,
    (37, 188): 1152,
    (97, 157): 384,
    (97, 158): 768,
    (196, 151): 384,
    (196, 152): 768,
}
_REVISION = "032eda5acee5891a030040c78c3c070a7828d745"
_TREE = "89eedf9d4c329ef2b24ae1dbf952e55383aaf4e0"


def _read_bounded(path: Path) -> bytes:
    with path.open("rb") as stream:
        data = stream.read(_MAX_BYTES + 1)
    if len(data) > _MAX_BYTES:
        raise ValueError("artifact byte budget exceeded")
    return data


@dataclass(frozen=True, slots=True)
class ImportedRup:
    variables: int
    clauses: tuple[Clause, ...]
    lines: tuple[Line, ...]
    cnf_sha256: str
    proof_sha256: str


def _rows(data: bytes) -> list[str]:
    if not data or len(data) > _MAX_BYTES or not data.endswith(b"\n"):
        raise ValueError("missing, oversized, or unterminated artifact")
    text = data.decode("ascii")
    rows = text[:-1].split("\n")
    if any(
        not row
        or row != row.strip()
        or "  " in row
        or any(character in row for character in "\r\t\v\f")
        for row in rows
    ):
        raise ValueError("noncanonical artifact whitespace")
    return rows


def _numbers(row: str) -> list[int]:
    fields = row.split(" ")
    if any(not _INTEGER.fullmatch(value) for value in fields):
        raise ValueError("noncanonical integer syntax")
    return [int(value) for value in fields]


def _clause(values: list[int], variables: int) -> Clause:
    if any(value == 0 or abs(value) > variables for value in values):
        raise ValueError("invalid clause variable")
    seen = set(values)
    if len(seen) != len(values) or any(-value in seen for value in values):
        raise ValueError("duplicate or complementary clause literal")
    return tuple((abs(value), value > 0) for value in values)


def parse(cnf: bytes, proof: bytes) -> ImportedRup:
    """Parse one canonical positive-only LRAT subset into typed HOL values."""
    rows = _rows(cnf)
    header = rows.pop(0).split(" ")
    if len(header) != 4 or header[:2] != ["p", "cnf"]:
        raise ValueError("invalid DIMACS header")
    variables, count = _numbers(" ".join(header[2:]))
    if not 1 <= variables <= _MAX_VARIABLES or not 1 <= count <= _MAX_CLAUSES:
        raise ValueError("DIMACS bounds exceeded")
    if len(rows) != count:
        raise ValueError("DIMACS clause count mismatch")
    clauses: list[Clause] = []
    for row in rows:
        values = _numbers(row)
        if not values or values[-1] != 0 or 0 in values[:-1]:
            raise ValueError("invalid clause terminator")
        clauses.append(_clause(values[:-1], variables))
    # Exact current fixture schema: source digest occupies all first 256 units.
    if count < 256 or any(
        len(clauses[i]) != 1 or clauses[i][0][0] != i + 1 for i in range(256)
    ):
        raise ValueError("missing or malformed source commitment units")
    proof_rows = _rows(proof)
    if len(proof_rows) > _MAX_STEPS:
        raise ValueError("proof step budget exceeded")
    additions: list[Line] = []
    for position, row in enumerate(proof_rows, 1):
        values = _numbers(row)
        if len(values) < 3 or values[0] != count + position:
            raise ValueError("proof IDs must be consecutive and fresh")
        # The typed import requires exactly two delimiters, with no data
        # after the hint list. Keep parsing independent of the RUP verifier.
        if values[-1] != 0 or values.count(0) != 2:
            raise ValueError("expected terminated target and hint lists")
        end = values.index(0, 1)
        hints = tuple(values[end + 1 : -1])
        if not hints or min(hints) < 1 or max(hints) >= values[0]:
            raise ValueError("only positive prior-clause hints are supported")
        target = _clause(values[1:end], variables)
        if not target and position != len(proof_rows):
            raise ValueError("proof continues after empty clause")
        additions.append((target, hints))
    if not additions or additions[-1][0]:
        raise ValueError("proof does not end in an empty clause")
    return ImportedRup(
        variables,
        tuple(clauses),
        tuple(additions),
        hashlib.sha256(cnf).hexdigest(),
        hashlib.sha256(proof).hexdigest(),
    )


def verify_snapshot(cnf: bytes, proof: bytes) -> tuple[int, int, int]:
    """Check the exact parsed byte snapshots with the existing RUP checker."""
    from devtools.verification.rup_lrat import verify

    with tempfile.TemporaryDirectory(prefix="rail-rup-import-") as directory:
        root = Path(directory)
        cnf_path = root / "snapshot.cnf"
        proof_path = root / "snapshot.lrat"
        cnf_path.write_bytes(cnf)
        proof_path.write_bytes(proof)
        return verify(cnf_path, proof_path, expected_cnf=cnf)


def parse_bound(cnf: bytes, proof: bytes, expected_cnf: bytes) -> ImportedRup:
    """Bind exact bytes to an independently reconstructed source snapshot."""
    if cnf != expected_cnf:
        raise ValueError("CNF does not match independently reconstructed source")
    imported = parse(cnf, proof)
    counts = (imported.variables, len(imported.clauses), len(imported.lines))
    if verify_snapshot(cnf, proof) != counts:
        raise ValueError("snapshot RUP result differs")
    return imported


def load_source_bound(seed: int, cut: int, cnf: Path, proof: Path) -> ImportedRup:
    """Rebuild the executable source miter from tracked code, once, before import.

    This fresh-clone route does not need retained machine-local receipts. Its
    source reconstruction is executable evidence, not a HOL refinement proof.
    """
    from devtools.verification.rail_cycle_source_verify import (
        _boundary_cnf,  # pyright: ignore[reportPrivateUsage]
        reconstruct,
    )

    if (seed, cut) not in _FIXTURES:
        raise ValueError("unsupported seed/cut")
    cnf_bytes, proof_bytes = _read_bounded(cnf), _read_bounded(proof)
    parse(cnf_bytes, proof_bytes)
    expected = _boundary_cnf(reconstruct(seed, cut=cut))
    return parse_bound(cnf_bytes, proof_bytes, expected)


def load_retained(root: Path, seed: int, cut: int) -> ImportedRup:
    """Cross-check retained bytes against development reports, not proof authority."""
    if (seed, cut) not in _FIXTURES:
        raise ValueError("unsupported seed/cut")
    producer = root / f"cli-{seed}-{cut}"
    checker = root / f"check-{seed}-{cut}"
    for directory in (producer, checker):
        guard = json.loads(_read_bounded(directory / "guard.json"))
        if (
            guard.get("outcome"),
            guard.get("child_returncode"),
            guard.get("cleanup_confirmed"),
        ) != ("completed", 0, True):
            raise ValueError("source receipt did not finish cleanly")
        for key in ("git_source_before", "git_source_after"):
            source: dict[str, object] | None = guard.get(key)
            if (
                not isinstance(source, dict)
                or source.get("git_commit") != _REVISION
                or source.get("git_tree") != _TREE
                or source.get("git_dirty") is not False
            ):
                raise ValueError("source receipt revision mismatch")
    source_report = json.loads(_read_bounded(checker / "stdout.log"))
    produced = json.loads(_read_bounded(producer / "stdout.log"))
    if (source_report.get("seed"), source_report.get("cut")) != (seed, cut):
        raise ValueError("source receipt fixture mismatch")
    if (produced.get("seed"), produced.get("cut")) != (seed, cut):
        raise ValueError("producer receipt fixture mismatch")
    period = _FIXTURES[seed, cut]
    if (
        source_report.get("period") != period
        or produced.get("period") != period
        or source_report.get("checked_phases") != 2 * period
        or source_report.get("anchor_words") != produced.get("anchor_words")
    ):
        raise ValueError("retained source geometry differs")
    tag = (
        f"seed{seed}-cover-return"
        if seed in (12, 37)
        else f"seed{seed}-cut{cut}-cover-return"
    )
    artifact = producer / "verification/rail_cycle_rup"
    cnf = _read_bounded(artifact / f"{tag}.cnf")
    proof = _read_bounded(artifact / f"{tag}.lrat")
    imported = parse(cnf, proof)
    if imported.cnf_sha256 != source_report.get(
        "cnf_sha256"
    ) or imported.cnf_sha256 != produced.get("cnf_sha256"):
        raise ValueError("source-bound CNF digest mismatch")
    if imported.proof_sha256 != produced.get("proof_sha256"):
        raise ValueError("proof digest mismatch")
    commitment = bytes(
        sum(
            int(imported.clauses[8 * byte + bit][0][1]) << (7 - bit) for bit in range(8)
        )
        for byte in range(32)
    )
    if produced.get("boundary_sha256") != commitment.hex():
        raise ValueError("source commitment units differ")
    counts = [imported.variables, len(imported.clauses), len(imported.lines)]
    if source_report.get("checker") != counts or produced.get("checker") != counts:
        raise ValueError("retained checker counts differ")
    if list(verify_snapshot(cnf, proof)) != counts:
        raise ValueError("snapshot RUP result differs")
    return imported


def supported_fixture(seed: int, cut: int) -> bool:
    """Identify the six bounded development fixtures without granting authority."""
    return (seed, cut) in _FIXTURES


def render_literal(value: Lit) -> str:
    """Render one typed HOL literal."""
    return f"({value[0]},{'True' if value[1] else 'False'})"


def render_clause(value: Clause) -> str:
    """Render one typed HOL clause."""
    return "[" + ",".join(map(render_literal, value)) + "]"


def render_line(value: Line) -> str:
    """Render one clause with its positive RUP hints."""
    target, hints = value
    return f"({render_clause(target)},[{','.join(map(str, hints))}])"


def project(data: ImportedRup) -> tuple[list[tuple[bool, list[Clause]]], list[Line]]:
    """Select exactly the used initial clauses and reindex every hint."""
    count = len(data.clauses)
    used = sorted({h for _, hs in data.lines for h in hs if 0 < h <= count})
    positions = {old: new for new, old in enumerate(used, 1)}
    blocks: list[tuple[bool, list[Clause]]] = []
    for index, clause in enumerate(data.clauses, 1):
        keep = index in positions
        if not blocks or blocks[-1][0] != keep:
            blocks.append((keep, []))
        blocks[-1][1].append(clause)
    lines: list[Line] = []
    for prior, (target, hints) in enumerate(data.lines):
        mapped: list[int] = []
        for hint in hints:
            if hint in positions:
                mapped.append(positions[hint])
            elif count < hint <= count + prior:
                mapped.append(len(used) + hint - count)
            else:
                raise ValueError("unmapped or forward proof hint")
        lines.append((target, tuple(mapped)))
    return blocks, lines


def uses_ordered_blocks(seed: int, cut: int) -> bool:
    """Only the four sessions with a Rail_RUP_Blocks parent use this layout."""
    return (seed, cut) in {(12, 108), (37, 188), (97, 158), (196, 152)}


def _render_database(
    imported: ImportedRup, name: str, width: int, blocked: bool
) -> str:
    def clauses(items: tuple[Clause, ...] | list[Clause]) -> str:
        rows = (
            ",".join(map(render_clause, items[i : i + width]))
            for i in range(0, len(items), width)
        )
        return "[\n  " + ",\n  ".join(rows) + "]"

    if not blocked:
        return (
            f"definition {name}_db :: rup_db where\n"
            f'  "{name}_db = {clauses(imported.clauses)}"\n\n'
        )
    blocks, _ = project(imported)
    rows = ",\n  ".join(f"({keep},{clauses(group)})" for keep, group in blocks)
    return (
        f'definition {name}_blocks :: "(bool \\<times> rup_db) list" where\n'
        f'  "{name}_blocks = [\n  {rows}]"\n\n'
        f"definition {name}_db :: rup_db where\n"
        f'  "{name}_db = concat (map snd {name}_blocks)"\n\n'
    )


def render(
    imported: ImportedRup, seed: int, cut: int, *, clauses_per_row: int = 1
) -> str:
    """Render data definitions only; no generated theorem or skipped proof."""
    if not supported_fixture(seed, cut):
        raise ValueError("unsupported seed/cut")
    if type(clauses_per_row) is not int or not 1 <= clauses_per_row <= 8:
        raise ValueError("invalid clause row width")
    name = f"rail_{seed}_{cut}"
    blocked = uses_ordered_blocks(seed, cut)
    owner = f"{name}_blocks_def " if blocked else ""
    database = _render_database(imported, name, clauses_per_row, blocked)
    proof = ",\n  ".join(map(render_line, imported.lines))
    return (
        f"theory Rail_RUP_{seed}_{cut}\n  imports Rail_RUP_Soundness.Rail_RUP_Soundness\nbegin\n\n"
        f"text \\<open>Untrusted parsed data; no physical source theorem is asserted.\\<close>\n\n"
        f"{database}"
        f'definition {name}_proof :: "rup_line list" where\n  "{name}_proof = [\n  {proof}]"\n\n'
        "ML \\<open>\n"
        f" val checked = @{{thms {owner}{name}_db_def {name}_proof_def}};\n"
        ' val _ = if null (Thm_Deps.all_oracles checked) then () else error "oracle";\n'
        ' val _ = if Thm_Deps.has_skip_proof checked then error "skipped proof" else ();\n'
        "\\<close>\n\nend\n"
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--receipts", type=Path)
    source.add_argument("--cnf", type=Path)
    parser.add_argument("--proof", type=Path)
    parser.add_argument("--seed", type=int, required=True)
    parser.add_argument("--cut", type=int, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.receipts is not None:
        if args.proof is not None:
            parser.error("--proof is only valid with --cnf")
        imported = load_retained(args.receipts, args.seed, args.cut)
    else:
        if args.cnf is None or args.proof is None:
            parser.error("--cnf requires --proof")
        imported = load_source_bound(args.seed, args.cut, args.cnf, args.proof)
    result = render(imported, args.seed, args.cut).encode("ascii")
    with args.output.open("xb") as stream:
        stream.write(result)
    print(
        json.dumps(
            {
                "seed": args.seed,
                "cut": args.cut,
                "cnf_sha256": imported.cnf_sha256,
                "proof_sha256": imported.proof_sha256,
                "hol_sha256": hashlib.sha256(result).hexdigest(),
                "variables": imported.variables,
                "clauses": len(imported.clauses),
                "additions": len(imported.lines),
            },
            sort_keys=True,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(run_reported(main))
