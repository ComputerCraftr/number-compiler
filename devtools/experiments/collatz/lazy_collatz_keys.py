"""Source-bound keys and exact geometry for symbolic Collatz projections."""

from dataclasses import dataclass

from number_compiler.arithmetic.contracts.scoped_handles import ActionProgramID


@dataclass(frozen=True, slots=True)
class _SummaryKey:
    program: ActionProgramID
    width: int


SummaryKey = _SummaryKey


@dataclass(frozen=True, slots=True)
class _SourceRangeKey:
    width: int


SourceRangeKey = _SourceRangeKey


@dataclass(frozen=True, slots=True)
class _ResultKey:
    kind: str
    steps: int


ResultKey = _ResultKey


@dataclass(frozen=True, slots=True)
class _ExactProgramWidth:
    """Typed geometry metadata for one source-bound symbolic program."""

    program: ActionProgramID
    width: int

    def __post_init__(self) -> None:
        if (
            type(self.program) is not ActionProgramID
            or self.program.kind != "program"
            or type(self.width) is not int
            or self.width <= 0
        ):
            raise ValueError("invalid exact Collatz program extent")


ExactProgramWidth = _ExactProgramWidth
