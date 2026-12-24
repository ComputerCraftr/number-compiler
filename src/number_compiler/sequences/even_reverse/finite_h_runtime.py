"""Opt-in finite H traversal with conservative typed source admission.

Staged experiment: no production release authority or future-period claim.
"""

from dataclasses import dataclass
from functools import cache
from types import ModuleType
from typing import cast

from number_compiler.arithmetic.fields.prefix_safety import PrefixSafety
from number_compiler.kernels import reflected_multiply_module
from number_compiler.sequences.even_reverse.core import bounded_product

_WIDTH_EFFECT = PrefixSafety(-1, -1)


@cache
def native_module() -> ModuleType | None:
    """Resolve the optional immutable installed capability once per process."""
    return reflected_multiply_module()


@dataclass(frozen=True, slots=True)
class RadixWidthAdmission:
    """Conservative physical radix-digit margin, not a valuation or exact cap."""

    seed_digit_upper: int
    safe_digit_limit: int
    safe_steps: int


def _admit_width(
    seed: int, radix: int, index: int, max_bits: int
) -> RadixWidthAdmission | None:
    # radix < 2^radix.bit_length, so every number below radix^limit fits.
    # For radix >= 2 the source has at most seed.bit_length radix digits.
    # One reflected multiplication by a multiplier <= radix grows by <=1.
    source_upper = max(1, seed.bit_length())
    limit = max_bits // radix.bit_length()
    balance = limit - source_upper
    if balance < 0:
        return None
    failure = _WIDTH_EFFECT.first_failing_copy(balance, index)
    safe = index if failure is None else failure
    return RadixWidthAdmission(source_upper, limit, safe)


def try_finite_prefix(
    seed: int,
    radix: int,
    multiplier: int,
    index: int,
    max_bits: int,
    *,
    max_cells: int = 32,
    scratch_ledger: object | None = None,
    scratch_owner: int | None = None,
) -> tuple[int, int] | None:
    """Return a completed physical prefix or decline before starting work.

    On unsupported input/native absence, no scalar step is executed. Native
    geometry refusal returns the already completed first physical step; a
    caller must continue it rather than replay. The finite H source/refinement
    theorem and native alignment remain required before production use.
    """
    if max_cells not in (32, 256):
        raise ValueError("unsupported finite H capacity")
    if max_cells == 256:
        from number_compiler.resources.ledger import ResourceLedger
        from number_compiler.sequences.even_reverse.wide_h_scratch import (
            WIDE_SCRATCH_NODES,
        )

        if not isinstance(scratch_ledger, ResourceLedger) or scratch_owner is None:
            raise ValueError("wide finite H requires an active scratch reservation")
        scratch_ledger.check_store_capacity(scratch_owner, 0, WIDE_SCRATCH_NODES)
    if seed == 0 or (radix, multiplier) not in {(6, 2), (6, 3), (14, 2)}:
        return None
    admission = _admit_width(seed, radix, index, max_bits)
    if admission is None:
        return None
    pairs = min((admission.safe_steps - 1) // 2, 1024)
    if pairs < 1:
        return None
    native = native_module()
    method = "finite_even_h_wide_batch" if max_cells == 256 else "finite_even_h_batch"
    batch = getattr(native, method, None)
    if not callable(batch):
        return None
    from number_compiler.sequences.even_reverse.finite_source import (
        admit_finite_radix_source,
    )

    admitted = admit_finite_radix_source(
        seed,
        radix,
        multiplier,
        max_bits,
        max_cells,
        scratch_ledger=scratch_ledger,
        scratch_owner=scratch_owner,
    )
    first, cells = admitted.first, admitted.cells
    del admitted
    if cells is None:
        return first, 1
    result: object = None
    values: tuple[object, ...] = ()
    output: object = None
    try:
        base = radix * radix
        result = batch(cells, radix, multiplier, pairs)
        if type(result) is not tuple:
            raise ArithmeticError("invalid finite H continuation")
        values = cast(tuple[object, ...], result)
        if len(values) != 2:
            raise ArithmeticError("invalid finite H continuation")
        output, completed = values
        if (
            type(output) is not bytes
            or not output
            or len(output) > max_cells
            or type(completed) is not int
            or not 0 <= completed <= pairs
            or any(cell >= base for cell in output)
            or output[-1] == 0
            or output[0] % radix == 0
            or (completed == 0 and output != cells)
        ):
            raise ArithmeticError("invalid finite H continuation")
        value = 0
        for cell in reversed(output):
            value = value * base + cell
        physical = bounded_product(multiplier, value, 0, max_bits)
        return physical, 1 + 2 * completed
    finally:
        # Release immutable chart references before the caller releases the
        # scratch reservation, even if the exception traceback is retained.
        cells = b""
        result = None
        values = ()
        output = None
        value = 0
        first = 0
