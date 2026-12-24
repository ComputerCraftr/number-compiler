#!/usr/bin/env python3
"""Generate a 1/7 bulk/diagonal RUP model; not a production refinement proof."""

from __future__ import annotations

from argparse import ArgumentParser
from pathlib import Path

from devtools.runs import run_reported

if not __debug__:
    raise RuntimeError("certificate generation requires enabled assertions")

# Retain the canonical terminating expansion for finite sources. This proof
# concerns the nonterminating branch only; it has no terminal carry or shift.
SEED = (1, 7)
PERIOD = 13
WIDTH = 6
MOVING = PERIOD * WIDTH
EXPECTED = (
    "142857",
    "769230",
    "879120",
    "318681",
    "252747",
    "010989",
    "241758",
    "164835",
    "659340",
    "439560",
    "736263",
    "945054",
    "780219",
)
EXPECTED_WORD = (
    "169649269564749187044363982221211840740830350730435250812955636017778788159259"
)


def rational_motif(num: int, den: int) -> tuple[int, ...]:
    """Exact long-division source binding, not a floating-point digit sample."""
    assert 0 < num < den
    remainder = num
    positions: dict[int, int] = {}
    digits: list[int] = []
    while remainder not in positions:
        assert remainder != 0
        positions[remainder] = len(digits)
        digit, remainder = divmod(10 * remainder, den)
        digits.append(digit)
    assert remainder == num and positions[remainder] == 0
    return tuple(digits)


def cycle_step(digits: tuple[int, ...], offset: int) -> tuple[int, ...]:
    """Pair (current digit, nearest upstream digit) in the fixed radix frame."""
    return tuple(
        (2 * digit + int(digits[(i + offset) % len(digits)] >= 5)) % 10
        for i, digit in enumerate(digits)
    )


def little_cone(seed: tuple[int, ...], sample: int, pairs: int) -> int:
    """Independent zero-anchored evaluation on a shrinking exact light cone."""

    def digit_at(index: int) -> int:
        return seed[(index - 1) % len(seed)] if index >= 1 else 0

    row = [digit_at(j) for j in range(sample - pairs, sample + pairs + 1)]
    for _ in range(pairs):
        # Direct digit/carry division; first pass keeps only right valid part,
        # second keeps only left valid part, so each pair shrinks both sides.
        right = [
            divmod(2 * row[j] + divmod(2 * row[j - 1], 10)[0], 10)[1]
            for j in range(1, len(row))
        ]
        row = [
            divmod(2 * right[j] + divmod(2 * right[j + 1], 10)[0], 10)[1]
            for j in range(len(right) - 1)
        ]
    assert len(row) == 1
    return row[0]


class Cnf:
    def __init__(self) -> None:
        self.variables = 0
        self.clauses: list[tuple[int, ...]] = []
        self.hints: list[int] = []

    def clause(self, *lits: int) -> int:
        self.clauses.append(lits)
        return len(self.clauses)

    def digit(self) -> tuple[int, ...]:
        a = tuple(range(self.variables + 1, self.variables + 11))
        self.variables += 10
        self.clause(*a)
        for i, left in enumerate(a):
            for right in a[i + 1 :]:
                self.clause(-left, -right)
        return a

    def pin(self, row: tuple[tuple[int, ...], ...], digits: tuple[int, ...]) -> None:
        for a, digit in zip(row, digits, strict=True):
            self.hints.append(self.clause(a[digit]))

    def apply(
        self,
        row: tuple[tuple[int, ...], ...],
        digits: tuple[int, ...],
        offset: int,
    ) -> tuple[tuple[int, ...], ...]:
        out = tuple(self.digit() for _ in row)
        for i, (a, y) in enumerate(zip(row, out, strict=True)):
            j = (i + offset) % len(row)
            b = row[j]
            for d in range(10):
                for e in range(10):
                    _carry, output = divmod(2 * d + (2 * e // 10), 10)
                    line = self.clause(-a[d], -b[e], y[output])
                    if (d, e) == (digits[i], digits[j]):
                        self.hints.append(line)
        return out

    def finish(self, path: Path, expected: list[int]) -> None:
        last = self.clause(*(-x for x in dict.fromkeys(expected)))
        cnf = f"p cnf {self.variables} {last}\n" + "".join(
            " ".join(map(str, row)) + " 0\n" for row in self.clauses
        )
        proof = f"{last + 1} 0 " + " ".join(map(str, (*self.hints, last))) + " 0\n"
        (path / "one_seventh.cnf").write_text(cnf, encoding="ascii")
        (path / "one_seventh.lrat").write_text(proof, encoding="ascii")
        print(
            f"CNF variables: {self.variables}; clauses: {last}; positive RUP hints: {len(self.hints)}"
        )


def main() -> None:
    opts = ArgumentParser(description=__doc__)
    opts.add_argument("output", type=Path)
    options = opts.parse_args()
    options.output.mkdir(parents=True, exist_ok=True)
    seed = rational_motif(*SEED)
    assert seed == (1, 4, 2, 8, 5, 7)
    # Rational motif certificate by an independent geometric series.
    assert int("".join(map(str, seed))) * SEED[1] == SEED[0] * (10**WIDTH - 1)

    cnf = Cnf()
    row = tuple(cnf.digit() for _ in range(WIDTH))
    cnf.pin(row, seed)
    digits: tuple[int, ...] = tuple(seed)
    states: list[tuple[int, ...]] = []
    vars_at_phase: list[tuple[tuple[int, ...], ...]] = []
    for _ in range(PERIOD):
        states.append(digits)
        vars_at_phase.append(row)
        row = cnf.apply(row, digits, -1)
        digits = cycle_step(digits, -1)
        row = cnf.apply(row, digits, +1)
        digits = cycle_step(digits, +1)

    # Equations modulo the known periodic spatial word; exported phase digits
    # are all forced, so equality to the seed constitutes invariant closure.
    assert digits == seed
    assert len(set(states)) == PERIOD
    assert tuple("".join(map(str, s)) for s in states) == EXPECTED
    expected = [row[i][v] for i, v in enumerate(seed)]
    for state_row, state in zip(vars_at_phase, states, strict=True):
        expected.extend(state_row[i][digit] for i, digit in enumerate(state))

    # Moving cut j = 1+t; j-t=1 stays in the authenticated fractional half.
    # j starts at the tenths digit, exactly the initial tail boundary.
    word = "".join(str(states[t % PERIOD][t % WIDTH]) for t in range(MOVING))
    assert word == EXPECTED_WORD
    independently = "".join(str(little_cone(seed, t + 1, t)) for t in range(2 * MOVING))
    assert independently == word * 2
    for lag in (MOVING // 2, MOVING // 3, MOVING // 13):
        assert word[0] != word[lag]
        print(f"Moving split at paired-step offset {lag}: {word[0]} != {word[lag]}")

    # Verify that the bulk answer cannot be asserted at the ordinary tenths cut.
    assert little_cone(seed, 1, 1) == 5 != states[1][0]
    print("Model 1/7 motif from exact long division; 13 paired-step bulk cycle")
    print("Moving cut j=1+t: primitive 78 paired steps, 156 physical-tick spacing")
    print(
        "Fixed tenths cut: paired step 1 is 5; bulk phase would incorrectly predict 7"
    )
    cnf.finish(options.output, expected)


if __name__ == "__main__":
    raise SystemExit(run_reported(main))
