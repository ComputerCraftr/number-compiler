"""Native delivery of selected faces of an authenticated C0 return."""

from __future__ import annotations

import os
from collections.abc import Callable as NativeCallable
from typing import TYPE_CHECKING, NamedTuple, Protocol, cast
from typing import cast as native_cast

from number_compiler.arithmetic.automata.bounded_return import SuffixReturnRefused
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.kernels import reflected_multiply_module
from number_compiler.resources.ledger import LedgerReservation, ResourceLedger
from number_compiler.resources.metric_keys import double_reverse as keys

from .c0_demand import charge_transfers
from .c0_pointed_aperture import EVEN_CUT, ODD_CUT
from .suffix_return_miter import validate_suffix_inlet

if TYPE_CHECKING:
    from number_compiler.arithmetic.automata.bounded_return import SuffixReturnCheck

    from .c0_pointed_aperture import C0PointedOwner, PackedC0Point, SuffixGeometry


class ResidualFaces(NamedTuple):
    current: bytes
    previous: bytes
    current_start: int
    previous_start: int
    units: int
    prior_units: int
    cells: int


class _Kernel(Protocol):
    def __call__(
        self,
        inlet: bytes,
        demand: int,
        period: int,
        quiet: int,
        offset: int,
        cap: int,
        start: int,
        count: int,
        prior_start: int,
        prior_count: int,
        /,
    ) -> tuple[bytes, bytes, int, int, bool, int, int]: ...


def native_faces(
    ledger: ResourceLedger,
    inlet: bytes,
    checked: SuffixReturnCheck,
    shape: SuffixGeometry,
    offset: int,
    max_cells: int,
    window: tuple[int, int] | None,
) -> ResidualFaces | None:
    """Use only the zero-exterior representative whose other faces were checked."""
    if max_cells < 0:
        raise SuffixReturnRefused("negative C0 residual allowance")
    if os.environ.get("NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY", "1") != "1":
        return None
    call = getattr(reflected_multiply_module(), "suffix_residual", None)
    if not callable(call):
        return None
    validate_suffix_inlet(inlet, checked)
    if (
        shape is not ODD_CUT
        and shape is not EVEN_CUT
        or checked.period != shape.period
        or checked.projected_digits != shape.projection
        or checked.quiet_first != int(shape is EVEN_CUT)
        or len(inlet) != shape.inlet
        or not 0 <= offset < shape.period
        or offset % 2
    ):
        raise ValueError("foreign native C0 return")
    start, stop = (0, shape.projection) if window is None else window
    if not 0 <= start < stop <= shape.projection:
        raise ValueError("unprotected native C0 face")
    count = stop - start
    if window is None:
        prior_start, prior_count = 0, shape.projection
    elif shape is EVEN_CUT:
        prior_start, prior_count = 412, 3
    else:
        prior_start, prior_count = 0, 0
    pairs = (offset if offset or not prior_count else shape.period - 2) // 2
    work = pairs * (2 * len(inlet) + 1 - checked.quiet_first)
    # The all-exterior certificate admits this zero-extended representative.
    # Transport both selected diagonals together through the existing side-4
    # exact action atlas. No second source row or phase table is needed.
    raw = getattr(reflected_multiply_module(), "raw_radix_faces", None)
    previous_offset = (offset + shape.period - 2) % shape.period
    far = max(offset, previous_offset if prior_count else 0)

    def shift(tick: int) -> int:
        return tick // 4 + (tick // 2 % 2) * checked.quiet_first

    end = max(
        shift(offset) + stop,
        shift(previous_offset) + prior_start + prior_count if prior_count else 0,
    )
    live = 2 * ((end + 3) // 4) + count + prior_count
    # Short direct pairs are cheaper, and wide requests do not fit the
    # selected-face workspace. Admission is decided before opening either
    # route. The existing numeric action cap is unchanged.
    if callable(raw) and far >= 256 and live + 32 <= 512:
        owner = ledger.register("C0-diagonal-residual", "observer-scratch")
        with LedgerReservation(ledger, owner) as scratch:
            scratch.reserve(nodes=128 + (2 * live + len(inlet) + 7) // 8)
            current, prior, units, previous, refused, stats = native_cast(
                NativeCallable[
                    ..., tuple[bytes, bytes, int, int, bool, tuple[int, ...]]
                ],
                raw,
            )(
                inlet,
                b"",
                2,
                offset,
                shift(offset) + start,
                count,
                shift(offset),
                previous_offset if prior_count else -1,
                shift(previous_offset) + prior_start if prior_count else 0,
                prior_count,
                shift(previous_offset) if prior_count else 0,
                max_cells,
            )
            cells, tiles, fringe, represented, visits, native_live = stats
            charge_transfers(ledger, 0, 0, cells)
            for metric, value in (
                (keys.DOUBLE_REVERSE_C0_RESIDUAL_DIAGONAL_TILES, tiles),
                (keys.DOUBLE_REVERSE_C0_RESIDUAL_DIAGONAL_FRINGE, fringe),
                (keys.DOUBLE_REVERSE_C0_RESIDUAL_DIAGONAL_REPRESENTED, represented),
                (keys.DOUBLE_REVERSE_C0_RESIDUAL_DIAGONAL_VISITS, visits),
                (keys.DOUBLE_REVERSE_C0_RESIDUAL_DIAGONAL_WORK, cells),
            ):
                ledger.bump(metric, value)
            if refused:
                raise SuffixReturnRefused("diagonal C0 residual exceeds cell budget")
            if (
                cells > max_cells
                or native_live != live
                or len(current) != count
                or len(prior) != prior_count
                or not 0 < units < 10
                or (start == 0 and current[0] != units)
                or prior_count
                and (
                    not 0 < previous < 10 or (prior_start == 0 and prior[0] != previous)
                )
                or max(current) > 9
                or max(prior, default=0) > 9
            ):
                raise ValueError("invalid diagonal C0 receiving face")
            ledger.bump(keys.DOUBLE_REVERSE_C0_NATIVE_RESIDUALS)
            return ResidualFaces(
                current,
                prior,
                start,
                prior_start,
                units,
                previous if prior_count else 0,
                cells,
            )
    if work > max_cells:
        raise SuffixReturnRefused("native C0 return exceeds cell budget")
    owner = ledger.register("C0-native-faces", "observer-scratch")
    with LedgerReservation(ledger, owner) as scratch:
        # Two buffers, output copies on both sides of the ABI and headers.
        scratch.reserve(
            nodes=128 + (2 * (len(inlet) + 1 + count + prior_count) + 7) // 8
        )
        current, prior, steps, cells, refused, units, previous = cast(_Kernel, call)(
            inlet,
            shape.projection,
            shape.period,
            checked.quiet_first,
            offset,
            max_cells,
            start,
            count,
            prior_start,
            prior_count,
        )
        charge_transfers(ledger, 0, steps, cells)
        if refused:
            raise SuffixReturnRefused("native C0 residual left its checked phase")
        if (
            steps != pairs
            or cells != work
            or type(current) is not bytes
            or type(prior) is not bytes
            or len(current) != count
            or len(prior) != prior_count
            or not 0 < units < 10
            or (start == 0 and current[0] != units)
            or prior_count
            and (not 0 < previous < 10 or (prior_start == 0 and prior[0] != previous))
            or max(current) > 9
            or max(prior, default=0) > 9
        ):
            raise ValueError("invalid native C0 transfer or receiving face")
        ledger.bump(keys.DOUBLE_REVERSE_C0_NATIVE_RESIDUALS)
        return ResidualFaces(current, prior, start, prior_start, units, previous, cells)


# The even dispatch runs only after the odd call returned. Both owners may
# still hold packed sources and full cold current/previous selections. Count
# those, the two SHA-256 bindings and even a separately live odd result.
# Snapshots and the native argument borrow those immutable byte objects.
_RETAINED = sum((s.cells + 1) // 2 + 2 * s.projection + 32 for s in (ODD_CUT, EVEN_CUT))
# Two rank rings, fringe faces, native answer plus temporary and published
# copies of both narrow ports. The static side-four table is not source data.
_CLIPPED_BITS = 8 * (_RETAINED + 2 * ODD_CUT.projection + 224 + 8 + 3 * 12)
# Reserve native stack/ABI objects, the 5000-entry read-only atlas and the
# other owner's point (including its receipt, seal and outstanding read).
_CLIPPED_NODES = 512 + 5000 * 4 // 8 + 512


def clipped_faces(
    source: C0PointedOwner,
    receipt: PackedC0Point,
    offset: int,
    max_cells: int,
    window: tuple[int, int] | None,
) -> ResidualFaces | None:
    """Borrow one authenticated even inlet before any decimal unpacking."""
    if (
        window is None
        or window[1] != 416
        or not 411 <= window[0] <= 413
        or os.environ.get("NUMBER_COMPILER_ENABLE_C0_CLIPPED_ATLAS") != "1"
        or os.environ.get("NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY", "1") != "1"
        or source.demand.max_state_bits < _CLIPPED_BITS
    ):
        return None
    source.validate_retained_rail(receipt)
    aperture, checked = receipt.aperture, receipt.returned
    if (
        source.demand.seed != 1
        or source.demand.generation != EVEN_CUT.anchor
        or source.demand.position != 0
        or aperture.seed != 1
        or aperture.generation != EVEN_CUT.anchor
        or aperture.source_generation != 9
        or aperture.phase != 2
        or checked is None
        or checked.period != EVEN_CUT.period
        or checked.projected_digits != EVEN_CUT.projection
        or checked.quiet_first != 1
        or checked.binding_bytes_checked != EVEN_CUT.inlet
        or len(checked.source_binding) != 32
        or not EVEN_CUT.inlet <= aperture.digit_count <= EVEN_CUT.cells
        or len(aperture.packed_digits) != (aperture.digit_count + 1) // 2
        or type(offset) is not int
        or offset % 2
        or not 0 <= offset < EVEN_CUT.period
    ):
        raise ValueError("foreign clipped C0 source")
    pairs = (offset or EVEN_CUT.period - 2) // 2
    # The intermediate half of each pair has one extra active column.
    required = pairs * (2 * EVEN_CUT.inlet + 1)
    if max_cells < required:
        return None
    call = getattr(reflected_multiply_module(), "clipped_reflected", None)
    if not callable(call):
        return None
    ledger = source.ledger
    owner = ledger.register("C0-clipped-faces", "observer-scratch")
    with LedgerReservation(ledger, owner) as scratch:
        try:
            scratch.reserve(nodes=_CLIPPED_NODES, entries=2)
        except BlockContextBudgetExceeded:
            return None
        start = window[0]
        result = call(aperture.packed_digits, offset, start, max_cells)
        charge_transfers(ledger, 0, pairs, required)
        source.validate_retained_rail(receipt)
        if type(result) is not tuple or len(cast(tuple[object, ...], result)) != 7:
            raise ValueError("invalid clipped C0 response")
        current, prior, units, previous, cells, tiles, faces = cast(
            tuple[bytes, bytes, int, int, int, int, int], result
        )
        if (
            type(current) is not bytes
            or type(prior) is not bytes
            or len(current) != 416 - start
            or len(prior) != 3
            or max(current) > 9
            or max(prior) > 9
            or any(type(v) is not int for v in (units, previous, cells, tiles, faces))
            or units not in (2, 4, 6, 8)
            or previous not in (2, 4, 6, 8)
            or (units < 5) != (offset % 4 == 0)
            or (previous < 5) == (units < 5)
            or cells != required
            or not 0 <= 16 * tiles <= cells
            or faces % 4
            or not 0 < faces <= 4 * 112 * (pairs // 2 + 3)
            or 4 * tiles > faces
        ):
            raise ValueError("invalid clipped C0 transfer or receiving face")
        ledger.bump(keys.DOUBLE_REVERSE_C0_NATIVE_RESIDUALS)
        ledger.bump(keys.DOUBLE_REVERSE_C0_CLIPPED_CALLS)
        ledger.bump(keys.DOUBLE_REVERSE_C0_CLIPPED_CELLS, cells)
        ledger.bump(keys.DOUBLE_REVERSE_C0_CLIPPED_TILES, tiles)
        ledger.bump(keys.DOUBLE_REVERSE_C0_CLIPPED_FACES, faces)
        peak = keys.DOUBLE_REVERSE_C0_CLIPPED_RESERVED_BITS_PEAK
        if (old := ledger.counters.get(peak, 0)) < _CLIPPED_BITS:
            ledger.bump(peak, _CLIPPED_BITS - old)
        return ResidualFaces(current, prior, start, 412, units, previous, cells)
