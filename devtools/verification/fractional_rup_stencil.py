#!/usr/bin/env python3
"""Generate a carry-stencil RUP model; not a production refinement proof."""

from __future__ import annotations

from argparse import ArgumentParser
from itertools import product
from math import isqrt
from pathlib import Path

from devtools.runs import run_reported
from devtools.verification.fractional_rup_repeating import Cnf

if not __debug__:
    raise RuntimeError("certificate generation requires enabled assertions")


def gate(
    cnf: Cnf, first: tuple[int, ...], second: tuple[int, ...]
) -> tuple[tuple[int, ...], dict[tuple[int, int], int]]:
    out = cnf.digit()
    table: dict[tuple[int, int], int] = {}
    for a, b in product(range(10), repeat=2):
        expected = (2 * a + (2 * b // 10)) % 10
        table[a, b] = cnf.clause(-first[a], -second[b], out[expected])
    return out, table


def fused(left: int, center: int, right: int) -> int:
    """Direct threshold decomposition of the two opposing carry passes."""
    mid = 2 * (center % 5) + int(left >= 5)
    high = (2 * (right % 5) + int(center >= 5)) >= 5
    return 2 * (mid % 5) + int(high)


def arithmetic_digit_oracle_sqrt2(j: int) -> int:
    """Certify a single physical digit from the exact algebraic specification."""
    if j < 0:
        return 0
    scaled_square = 2 * 10 ** (2 * j)
    lower = isqrt(scaled_square)
    assert lower * lower <= scaled_square < (lower + 1) * (lower + 1)
    return lower % 10


def algebraic_prefix() -> str:
    return "".join(
        str(fused(*(arithmetic_digit_oracle_sqrt2(i) for i in range(j - 1, j + 2))))
        for j in range(17)
    )


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    path = parser.parse_args().output
    path.mkdir(parents=True, exist_ok=True)
    cnf = Cnf()
    domains: list[int] = []
    sources: list[tuple[int, ...]] = []
    for _ in range(3):
        domains.append(len(cnf.clauses) + 1)
        sources.append(cnf.digit())
    left, middle, right = sources
    first, first_rules = gate(cnf, middle, left)
    second, second_rules = gate(cnf, right, middle)
    result, result_rules = gate(cnf, first, second)
    reference = cnf.digit()
    ref_rules: dict[tuple[int, int, int], int] = {}
    for a, b, c in product(range(10), repeat=3):
        ref_rules[a, b, c] = cnf.clause(
            -left[a], -middle[b], -right[c], reference[fused(a, b, c)]
        )
    mismatch = [cnf.clause(-result[d], -reference[d]) for d in range(10)]
    last_cnf = len(cnf.clauses)
    lrat: list[str] = []

    def add(lits: tuple[int, ...], hints: tuple[int, ...]) -> int:
        index = last_cnf + len(lrat) + 1
        line = " ".join(map(str, (index, *lits, 0, *hints, 0)))
        lrat.append(line + "\n")
        return index

    blockers: dict[tuple[int, int, int], int] = {}
    for a, b, c in product(range(10), repeat=3):
        d = (2 * b + (2 * a // 10)) % 10
        e = (2 * c + (2 * b // 10)) % 10
        want = fused(a, b, c)
        blockers[a, b, c] = add(
            (-left[a], -middle[b], -right[c]),
            (
                first_rules[b, a],
                second_rules[c, b],
                result_rules[d, e],
                ref_rules[a, b, c],
                mismatch[want],
            ),
        )

    pair_blockers = {
        (a, b): add(
            (-left[a], -middle[b]),
            (*tuple(blockers[a, b, c] for c in range(10)), domains[2]),
        )
        for a, b in product(range(10), repeat=2)
    }
    left_blockers = [
        add((-left[a],), (*tuple(pair_blockers[a, b] for b in range(10)), domains[1]))
        for a in range(10)
    ]
    add((), (*left_blockers, domains[0]))
    dimacs = f"p cnf {cnf.variables} {last_cnf}\n" + "".join(
        " ".join(map(str, row)) + " 0\n" for row in cnf.clauses
    )
    (path / "stencil.cnf").write_text(dimacs, encoding="ascii")
    (path / "stencil.lrat").write_text("".join(lrat), encoding="ascii")
    digits = algebraic_prefix()
    assert digits == "56568520712941623"
    print(
        f"CNF variables: {cnf.variables}; clauses: {last_cnf}; RUP steps: {len(lrat)}"
    )
    print(
        f"Model algebraic finite projection: sqrt(2) -> {digits[0]}.{digits[1:]}... (one paired step)"
    )


if __name__ == "__main__":
    raise SystemExit(run_reported(main))
