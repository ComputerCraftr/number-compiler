"""Emit a bounded Seed37 window carry miter and positive-hint RUP proof.

The CNF compares zero-filled representatives of each local digit pair.
A separate dense check probes locality without proving it for arbitrary rows.
It is not a physical source-entry, full-cover, driver-wrap, or period proof.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path

from devtools.runs import run_reported
from devtools.verification.rail_joint_invariant import rail_row
from devtools.verification.rup_lrat import verify


def generate(output: Path) -> tuple[Path, Path]:
    """Build separate implementation/oracle tables and a RUP derivation."""
    clauses: list[tuple[int, ...]] = []
    next_variable = 0

    def clause(*literals: int) -> int:
        clauses.append(literals)
        return len(clauses)

    def domain(size: int) -> tuple[tuple[int, ...], int]:
        nonlocal next_variable
        values = tuple(range(next_variable + 1, next_variable + size + 1))
        next_variable += size
        atleast = clause(*values)
        for i, left in enumerate(values):
            for right in values[i + 1 :]:
                clause(-left, -right)
        return values, atleast

    directions, direction_domain = domain(2)
    positions, position_domain = domain(5)
    left, left_domain = domain(10)
    neighbor, neighbor_domain = domain(10)
    actual, _ = domain(10)
    expected, _ = domain(10)
    actual_rules: dict[tuple[int, int, int, int], int] = {}
    expected_rules: dict[tuple[int, int, int, int], int] = {}
    for direction in range(2):
        for position in range(5):
            for x in range(10):
                for y in range(10):
                    window = bytearray(5)
                    window[position] = x
                    adjacent = position + (1 if direction else -1)
                    inlet = 0
                    if 0 <= adjacent < 5:
                        window[adjacent] = y
                    else:
                        inlet = y
                    observed = rail_row(bytes(window), bool(direction), inlet)[position]
                    oracle = divmod(2 * x + int(y >= 5), 10)[1]
                    dense = bytearray([7] * 5)
                    dense[position] = x
                    if 0 <= adjacent < 5:
                        dense[adjacent] = y
                    probe = rail_row(bytes(dense), bool(direction), inlet)[position]
                    if observed != oracle or probe != oracle:
                        raise ValueError(
                            "source carry differs from independent scalar oracle"
                        )
                    key = (direction, position, x, y)
                    antecedent = (
                        -directions[direction],
                        -positions[position],
                        -left[x],
                        -neighbor[y],
                    )
                    actual_rules[key] = clause(*antecedent, actual[observed])
                    expected_rules[key] = clause(*antecedent, expected[oracle])
    mismatch = [clause(-actual[digit], -expected[digit]) for digit in range(10)]
    initial = len(clauses)
    additions: list[str] = []

    def add(literals: tuple[int, ...], hints: tuple[int, ...]) -> int:
        index = initial + len(additions) + 1
        additions.append(" ".join(map(str, (index, *literals, 0, *hints, 0))) + "\n")
        return index

    blockers: dict[tuple[int, int, int, int], int] = {}
    for direction in range(2):
        for position in range(5):
            for x in range(10):
                for y in range(10):
                    key = (direction, position, x, y)
                    output_digit = divmod(2 * x + int(y >= 5), 10)[1]
                    blockers[key] = add(
                        (
                            -directions[direction],
                            -positions[position],
                            -left[x],
                            -neighbor[y],
                        ),
                        (
                            actual_rules[key],
                            expected_rules[key],
                            mismatch[output_digit],
                        ),
                    )
    pairs = {
        (direction, position, x): add(
            (-directions[direction], -positions[position], -left[x]),
            (
                *tuple(blockers[direction, position, x, y] for y in range(10)),
                neighbor_domain,
            ),
        )
        for direction in range(2)
        for position in range(5)
        for x in range(10)
    }
    positions_blocked = {
        (direction, position): add(
            (-directions[direction], -positions[position]),
            (*tuple(pairs[direction, position, x] for x in range(10)), left_domain),
        )
        for direction in range(2)
        for position in range(5)
    }
    singles = [
        add(
            (-directions[direction],),
            (
                *tuple(positions_blocked[direction, position] for position in range(5)),
                position_domain,
            ),
        )
        for direction in range(2)
    ]
    add((), (*singles, direction_domain))
    output.mkdir(parents=True, exist_ok=True)
    cnf, proof = output / "seed37-local.cnf", output / "seed37-local.lrat"
    cnf.write_text(
        f"p cnf {next_variable} {initial}\n"
        + "".join(" ".join(map(str, (*row, 0))) + "\n" for row in clauses),
        encoding="ascii",
    )
    proof.write_text("".join(additions), encoding="ascii")
    return cnf, proof


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    cnf, proof = generate(args.output)
    variables, clauses, steps = verify(cnf, proof)
    print(
        json.dumps({"variables": variables, "clauses": clauses, "rup_additions": steps})
    )


if __name__ == "__main__":
    raise SystemExit(run_reported(main))
