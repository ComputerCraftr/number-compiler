"""Checked edge observation records and their publication snapshots."""

from dataclasses import dataclass
from typing import Literal

from number_compiler.arithmetic.contracts.input_validation import require_integer


@dataclass(frozen=True, slots=True)
class ReverseBoundaryWindowObservation:
    """Source/index-bound edge certificate; it never claims a full endpoint."""

    status: Literal["available", "unavailable"]
    seed: int
    steps: int
    target_width: int | None
    prefix: str
    suffix: str
    window_digits: int | None
    boundary_states: int
    relation_cache_hits: int
    relation_cache_misses: int
    relation_operations: int
    reason: str | None
    full_integer_powered: Literal[False] = False

    def __post_init__(self) -> None:
        require_integer(self.seed, "boundary source", 0)
        require_integer(self.steps, "boundary steps", 0)
        require_integer(self.boundary_states, "boundary state count", 0)
        require_integer(self.relation_cache_hits, "boundary cache hits", 0)
        require_integer(self.relation_cache_misses, "boundary cache misses", 0)
        require_integer(self.relation_operations, "boundary relation operations", 0)
        if self.status not in ("available", "unavailable"):
            raise ValueError("unknown boundary observation status")
        if self.full_integer_powered is not False:
            raise ValueError(
                "a boundary observation cannot claim full integer powering"
            )
        if self.status == "available":
            if (
                type(self.target_width) is not int
                or self.target_width < 1
                or type(self.window_digits) is not int
                or self.window_digits < 2
                or self.boundary_states < 1
                or self.reason is not None
            ):
                raise ValueError("available boundary observation is incomplete")
            if (
                type(self.prefix) is not str
                or type(self.suffix) is not str
                or len(self.prefix) > self.window_digits
                or len(self.suffix) > self.window_digits
                or not self.prefix.isdigit()
                or not self.suffix.isdigit()
            ):
                raise ValueError("available boundary digits are malformed")
        elif (
            self.target_width is not None
            or self.prefix != ""
            or self.suffix != ""
            or type(self.reason) is not str
            or not self.reason
        ):
            raise ValueError("unavailable boundary observation must explain refusal")


@dataclass(frozen=True, slots=True)
class BoundaryObservationCacheRecord:
    """Immutable result and mutation snapshot stored as one audited payload."""

    observation: ReverseBoundaryWindowObservation
    fields: tuple[object, ...]


def observation_fields(
    result: ReverseBoundaryWindowObservation,
) -> tuple[object, ...]:
    return (
        result.status,
        result.seed,
        result.steps,
        result.target_width,
        result.prefix,
        result.suffix,
        result.window_digits,
        result.boundary_states,
        result.relation_cache_hits,
        result.relation_cache_misses,
        result.relation_operations,
        result.reason,
        result.full_integer_powered,
    )
