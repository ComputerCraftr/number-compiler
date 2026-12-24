"""Check a bounded positive-hint RUP-only LRAT proof, without RAT or deletion.

This independent executable checker is not an Isabelle theorem or a proof
that a particular CNF correctly encodes its stated physical property.
"""

from __future__ import annotations

import argparse
import json
import re
from pathlib import Path

from devtools.runs import run_reported

_INTEGER = re.compile(r"(?:0|-?[1-9][0-9]*)\Z")
_MAX_BYTES = 16_000_000
_MAX_VARIABLES = 100_000
_MAX_CLAUSES = 500_000
_MAX_STEPS = 500_000


def _tokens(line: str) -> list[int]:
    fields = line.split()
    if not fields or any(_INTEGER.fullmatch(field) is None for field in fields):
        raise ValueError("noncanonical or unsupported integer syntax")
    return [int(field) for field in fields]


def _clause(literals: list[int], variables: int) -> tuple[int, ...]:
    if any(literal == 0 or abs(literal) > variables for literal in literals):
        raise ValueError("clause contains an invalid variable")
    seen = set(literals)
    if len(seen) != len(literals) or any(-literal in seen for literal in literals):
        raise ValueError("duplicate or complementary literal")
    return tuple(literals)


def _lines(path: Path, expected: bytes | None = None) -> list[str]:
    if not path.is_file() or path.stat().st_size > _MAX_BYTES:
        raise ValueError("missing or oversized proof input")
    with path.open("rb") as stream:
        payload = stream.read(_MAX_BYTES + 1)
    if len(payload) > _MAX_BYTES:
        raise ValueError("oversized proof input")
    if expected is not None and payload != expected:
        raise ValueError(
            "boundary CNF does not match independently reconstructed source"
        )
    text = payload.decode("ascii")
    return [
        line.strip()
        for line in text.splitlines()
        if line.strip() and not line.lstrip().startswith("c ")
    ]


def _cnf(path: Path, expected: bytes | None) -> tuple[int, dict[int, tuple[int, ...]]]:
    lines = _lines(path, expected)
    if not lines:
        raise ValueError("missing DIMACS header")
    header = lines.pop(0).split()
    if len(header) != 4 or header[:2] != ["p", "cnf"]:
        raise ValueError("invalid DIMACS header")
    counts = _tokens(" ".join(header[2:]))
    variables, count = counts
    if not 1 <= variables <= _MAX_VARIABLES or not 1 <= count <= _MAX_CLAUSES:
        raise ValueError("DIMACS bounds exceeded")
    if len(lines) != count:
        raise ValueError("DIMACS clause count mismatch")
    clauses: dict[int, tuple[int, ...]] = {}
    for index, line in enumerate(lines, 1):
        row = _tokens(line)
        if not row or row[-1] != 0 or 0 in row[:-1]:
            raise ValueError("DIMACS requires exactly one terminal zero per line")
        clauses[index] = _clause(row[:-1], variables)
    return variables, clauses


def verify(
    cnf: Path, proof: Path, *, expected_cnf: bytes | None = None
) -> tuple[int, int, int]:
    """Return variable, initial-clause and addition counts after an empty RUP."""
    variables, clauses = _cnf(cnf, expected_cnf)
    initial = len(clauses)
    lines = _lines(proof)
    if not lines or len(lines) > _MAX_STEPS:
        raise ValueError("empty or oversized proof")
    concluded = False
    for step, line in enumerate(lines, 1):
        row = _tokens(line)
        if len(row) < 3 or row[0] != initial + step:
            raise ValueError("proof IDs must be consecutive and fresh")
        try:
            split = row.index(0, 1)
        except ValueError as error:
            raise ValueError("missing clause terminator") from error
        if row[-1] != 0 or 0 in row[split + 1 : -1]:
            raise ValueError("invalid hint terminator")
        target = _clause(row[1:split], variables)
        hints = row[split + 1 : -1]
        if not hints or any(hint <= 0 or hint >= row[0] for hint in hints):
            raise ValueError("RUP requires positive prior-clause hints")
        assignment: dict[int, bool] = {abs(lit): lit < 0 for lit in target}
        conflict = False
        for position, hint in enumerate(hints):
            if hint not in clauses:
                raise ValueError("missing hinted clause")
            pending: list[int] = []
            for literal in clauses[hint]:
                value = assignment.get(abs(literal))
                if value is None:
                    pending.append(literal)
                elif value == (literal > 0):
                    raise ValueError("hint is already satisfied")
            if not pending:
                if position != len(hints) - 1:
                    raise ValueError("unused hints after RUP conflict")
                conflict = True
            elif len(pending) == 1:
                literal = pending[0]
                assignment[abs(literal)] = literal > 0
            else:
                raise ValueError("hint is not unit under current assignment")
        if not conflict:
            raise ValueError("RUP hints did not derive a conflict")
        clauses[row[0]] = target
        if not target:
            if step != len(lines):
                raise ValueError("proof has additions after empty clause")
            concluded = True
    if not concluded:
        raise ValueError("proof does not end with an empty RUP clause")
    return variables, initial, len(lines)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cnf", type=Path)
    parser.add_argument("proof", type=Path)
    args = parser.parse_args()
    variables, clauses, steps = verify(args.cnf, args.proof)
    print(
        json.dumps({"variables": variables, "clauses": clauses, "rup_additions": steps})
    )


if __name__ == "__main__":
    raise SystemExit(run_reported(main))
