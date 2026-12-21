"""Shared demand and work limit for physical C0 aperture owners."""

from dataclasses import dataclass, fields

C0_CELL_CAP = 8 * 1024 * 1024


@dataclass(frozen=True, slots=True)
class C0PointedDemand:
    """A physical point and its receiving policy, distinct from action IDs."""

    seed: int
    generation: int
    position: int
    max_steps: int
    max_state_bits: int

    def exact(self) -> bool:
        return type(self) is C0PointedDemand and all(
            type(getattr(self, field.name)) is int for field in fields(self)
        )
