"""Construct finite one-hot rail formulas separately from their RUP checker."""

from pathlib import Path


class RailFormula:
    def __init__(self) -> None:
        self.variables = 0
        self.clauses: list[tuple[int, ...]] = []
        self.additions: list[str] = []

    def clause(self, *literals: int) -> int:
        if self.additions:
            raise ValueError("formula already sealed for proof additions")
        self.clauses.append(literals)
        return len(self.clauses)

    def domain(self, size: int) -> tuple[tuple[int, ...], int]:
        values = tuple(range(self.variables + 1, self.variables + size + 1))
        self.variables += size
        at_least = self.clause(*values)
        for index, left in enumerate(values):
            for right in values[index + 1 :]:
                self.clause(-left, -right)
        return values, at_least

    def add(self, literals: tuple[int, ...], hints: tuple[int, ...]) -> int:
        index = len(self.clauses) + len(self.additions) + 1
        self.additions.append(
            " ".join(map(str, (index, *literals, 0, *hints, 0))) + "\n"
        )
        return index

    def write(self, output: Path, tag: str) -> tuple[Path, Path]:
        output.mkdir(parents=True, exist_ok=True)
        cnf, proof = output / f"{tag}.cnf", output / f"{tag}.lrat"
        cnf.write_text(
            f"p cnf {self.variables} {len(self.clauses)}\n"
            + "".join(" ".join(map(str, (*row, 0))) + "\n" for row in self.clauses),
            encoding="ascii",
        )
        proof.write_text("".join(self.additions), encoding="ascii")
        return cnf, proof
