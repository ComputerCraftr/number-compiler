"""Native delivery of selected faces of an authenticated C0 return."""

from __future__ import annotations

import os
from typing import TYPE_CHECKING, NamedTuple, Protocol, cast

from number_compiler.kernels import reflected_multiply_module
from number_compiler.resources.ledger import LedgerReservation, ResourceLedger
from number_compiler.resources.metric_keys import double_reverse as keys

from .c0_pointed_aperture import EVEN_CUT, ODD_CUT, charge_transfers
from .suffix_return_miter import SuffixReturnRefused, validate_suffix_inlet

if TYPE_CHECKING:
    from .c0_pointed_aperture import SuffixGeometry
    from .suffix_return_miter import SuffixReturnCheck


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
