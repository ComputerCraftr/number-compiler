"""Once-checked, source-bound entry for the small growing-edge action."""

from dataclasses import dataclass
from functools import lru_cache

from number_compiler.arithmetic.fields.radix import value_from_lsd_digits

from .boundary_cycles import CANDIDATE_COMPONENTS
from .packed_c0_aperture import reverse_double_digits
from .temporal_hashlife_borders import PHYSICAL_GROWTH_CYCLES, edge_phase
from .temporal_mixed_adic_consumer import certified_edge_action, source_entry_word

# Total source widths charged through the fixed tick-16 anchor.
GROWING_ANCHOR_CELLS = 61


@dataclass(frozen=True, slots=True)
class GrowingSourceAnchor:
    """The physical tick and unfolded edge of one checked seed source."""

    tick: int
    width: int
    phase: int
    edge: int
    digits: bytes
    source_cells: int
    peak_bits: int


@lru_cache(maxsize=1)
def _checked_seed1_growing_anchor_data() -> tuple[int, int, int, int, bytes, int, int]:
    """Check the constant-size source prefix once, never on each demand."""
    certified_edge_action()
    source = source_entry_word(1, 9, max_state_bits=4096)
    if source is None:
        raise ValueError("missing seed-1 C0 entry")
    entry, row, work = source
    if entry.generation != 9 or entry.phase != 1 or row != (2, 4, 3, 7, 1):
        raise ValueError("foreign seed-1 C0 entry")
    phase = entry.phase
    peak = value_from_lsd_digits(row, 10).bit_length()
    for _ in range(7):
        width = len(row)
        work += width
        row = reverse_double_digits(row)
        while len(row) > 1 and row[-1] == 0:
            row = row[:-1]
        if len(row) < 2 or len(row) != width + PHYSICAL_GROWTH_CYCLES[phase][0]:
            raise ValueError("seed-1 C0 growth mismatch")
        phase = (phase + 1) % 4
        edge = (row[-1], row[-2], row[1], row[0])
        if (
            edge not in CANDIDATE_COMPONENTS[0]
            or edge_phase(edge[:2], edge[2:]) != phase
        ):
            raise ValueError("seed-1 C0 edge mismatch")
        peak = max(peak, value_from_lsd_digits(row, 10).bit_length())
    digits = bytes(reversed(row))
    if phase != 0 or digits != bytes((1, 7, 7, 8, 1, 5, 6, 8)):
        raise ValueError("seed-1 growing anchor mismatch")
    if work != GROWING_ANCHOR_CELLS:
        raise ValueError("growing anchor work changed")
    return (16, len(row), phase, -4, digits, work, peak)


def checked_seed1_growing_anchor() -> GrowingSourceAnchor:
    """Issue a fresh immutable wrapper around the checked constant data."""
    return GrowingSourceAnchor(*_checked_seed1_growing_anchor_data())
