"""Finite source-inlet closure for a demanded low decimal projection.

A successful check establishes that the supplied low inlet has the same
projection after each complete return. The caller authenticates the inlet,
the physical C0 phase and the source width before using this finite result.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from hashlib import sha256
from sys import getsizeof

from number_compiler.resources.ledger import LedgerReservation, ResourceLedger
from number_compiler.sequences.double_reverse.dyadic_residue import two_tick_aperture


class SuffixReturnRefused(ValueError):
    """The finite closure split or exceeded its configured work bound."""


@dataclass(frozen=True, slots=True)
class SuffixReturnSelection:
    """A selected projection and its predecessor in the certified return.

    The wrapped predecessor at offset zero is established only after one
    complete return. The caller authenticates any earlier physical source.
    """

    offset: int
    current: bytes
    previous: bytes
    previous_requires_return: bool
    symbolic_pair_transfers: int = 0
    transfer_cells: int = 0
    binding_bytes_checked: int = 0


@dataclass(frozen=True, slots=True)
class SuffixReturnCheck:
    """Checked same-chart return and work used by its finite miter."""

    period: int
    projected_digits: int
    quiet_first: int
    passes: int
    edges: int
    symbolic_pair_transfers: int
    transfer_cells: int
    maximum_phase_states: int
    workspace_bytes_reserved: int
    selection: SuffixReturnSelection | None = None
    source_binding: bytes = b""
    binding_bytes_checked: int = 0


def _source_binding(inlet: bytes, period: int, demand: int, quiet: int) -> bytes:
    """Bind a return receipt to the inlet and all its observable chart fields."""
    digest = sha256(b"double-reverse-suffix-return-v1\0")
    for number in (period, demand, quiet, len(inlet)):
        word = number.to_bytes(max(1, (number.bit_length() + 7) // 8), "big")
        digest.update(len(word).to_bytes(8, "big"))
        digest.update(word)
    digest.update(inlet)
    return digest.digest()


def check_suffix_return(
    ledger: ResourceLedger,
    inlet: bytes,
    *,
    period: int,
    demand: int,
    max_states: int,
    max_edges: int,
    max_passes: int,
    max_cells: int,
    capture_offset: int | None = None,
    on_work: Callable[[int, int, int], None] | None = None,
) -> SuffixReturnCheck:
    """Check a four-tick local return against both exterior carry classes.

    The input is an exact units-first inlet. All states at a given phase must
    agree on the demanded digits and their first two-tick successors. Each
    pass examines both threshold classes of exterior digits from every state.
    For a source of length L, the first transfer requests L - quiet cells.
    Its slices discard the doubled exterior digit and retain only whether it
    is at least five. The representatives 0 and 5 cover all ten digits.
    Repeating passes until the returning inlet set is contained in the initial
    set proves successor closure without retaining a phase-by-phase table.

    This check certifies no source provenance and makes no statement about
    the leading digits. The caller must bind the exact inlet to a live source
    and independently establish its C0 chart and width clock.

    An optional even capture offset selects one projection and the prior
    projection during the same all-exterior check. At offset zero, the prior
    projection belongs to the end of a completed return, not necessarily to
    the physical tick immediately preceding the initial inlet.

    When supplied, `on_work` receives checked edges, symbolic pair transfers
    and transfer-cell visits exactly once, including on a bounded refusal.
    """
    if (
        type(ledger) is not ResourceLedger
        or type(inlet) is not bytes
        or type(demand) is not int
        or type(period) is not int
        or type(max_states) is not int
        or type(max_edges) is not int
        or type(max_passes) is not int
        or type(max_cells) is not int
        or (on_work is not None and not callable(on_work))
        or (
            capture_offset is not None
            and (
                type(capture_offset) is not int
                or capture_offset < 0
                or capture_offset >= period
                or capture_offset % 2
            )
        )
        or not 3 <= demand < len(inlet)
        or not inlet[0]
        or any(digit > 9 for digit in inlet)
        or period < 4
        or period % 4
        or min(max_states, max_edges, max_passes, max_cells) < 1
        or max_states > 256
        or len(inlet) > 4096
    ):
        raise ValueError("invalid suffix return miter request")

    context = len(inlet)
    # In two ticks, output i depends on input i+quiet-2 through i+quiet.
    # All live alternatives agree through the demand, so only the two cells
    # at its inner boundary and the uncertain collar require separate work.
    cut = max(2, demand - 2)
    checked_tail = demand - cut
    collar_size = context - demand
    set_table_bytes = getsizeof(set[bytes]()) + 128 * max_states
    word_bytes = getsizeof(b"") + context + 2
    collar_bytes = getsizeof(b"") + collar_size + 2
    workspace_bytes = (
        3 * set_table_bytes
        + 3 * max_states * collar_bytes
        + (19 if capture_offset is not None else 14) * word_bytes
    )
    edges = cells = transfers = 0
    owner = ledger.register(
        f"suffix-return-miter-{ledger.owner_count}", "observer-scratch"
    )
    try:
        with LedgerReservation(ledger, owner) as scratch:
            scratch.reserve(nodes=(workspace_bytes + 7) // 8)
            quiet = int(inlet[0] < 5)
            initial = {inlet[demand:]}
            maximum = 1
            selection: SuffixReturnSelection | None = None

            def transfer(source: bytes, shift: int, width: int) -> bytes:
                nonlocal cells, transfers
                # The two directed sweeps each visit the input geometry.
                charged = len(source) + width
                if cells + charged > max_cells:
                    raise SuffixReturnRefused("suffix return cell budget exceeded")
                cells += charged
                transfers += 1
                return two_tick_aperture(source, shift, width)

            for pass_number in range(1, max_passes + 1):
                states = initial.copy()
                reference = inlet
                selected_current: bytes | None = None
                selected_previous: bytes | None = None
                previous_middle: bytes | None = None
                for quartet in range(period // 4):
                    next_states: set[bytes] = set()
                    mid_reference = transfer(
                        reference + b"\0", quiet, context + 1 - quiet
                    )
                    next_reference = transfer(mid_reference, 1 - quiet, context)
                    if (
                        not reference[0]
                        or int(reference[0] < 5) != quiet
                        or not mid_reference[0]
                        or int(mid_reference[0] < 5) != 1 - quiet
                        or not next_reference[0]
                        or int(next_reference[0] < 5) != quiet
                    ):
                        raise SuffixReturnRefused("suffix miter violates its C0 phase")
                    for collar in states:
                        for exterior in (0, 5):
                            if edges == max_edges:
                                raise SuffixReturnRefused(
                                    "suffix return edge budget exceeded"
                                )
                            source_tail = (
                                reference[cut - 2 : demand]
                                + collar
                                + bytes((exterior,))
                            )
                            middle_tail = transfer(
                                source_tail, quiet, context + 1 - quiet - cut + 2
                            )[2:]
                            if middle_tail[:checked_tail] != mid_reference[cut:demand]:
                                raise SuffixReturnRefused(
                                    "suffix miter splits at a paired phase"
                                )
                            middle_collar = middle_tail[checked_tail:]
                            successor_tail = transfer(
                                mid_reference[cut - 2 : demand] + middle_collar,
                                1 - quiet,
                                context - cut + 2,
                            )[2:]
                            if (
                                successor_tail[:checked_tail]
                                != next_reference[cut:demand]
                            ):
                                raise SuffixReturnRefused(
                                    "suffix miter splits at a return phase"
                                )
                            successor = successor_tail[checked_tail:]
                            edges += 1
                            if successor not in next_states:
                                if len(next_states) >= max_states:
                                    raise SuffixReturnRefused(
                                        "suffix return state budget exceeded"
                                    )
                                next_states.add(successor)
                    if capture_offset == 4 * quartet:
                        selected_current = reference[:demand]
                        selected_previous = previous_middle
                    if capture_offset == 4 * quartet + 2:
                        selected_current = mid_reference[:demand]
                        selected_previous = reference[:demand]
                    if capture_offset == 4 * (quartet + 1) or (
                        capture_offset == 0 and quartet + 1 == period // 4
                    ):
                        previous_middle = mid_reference[:demand]
                    states = next_states
                    reference = next_reference
                    maximum = max(maximum, len(states))
                if capture_offset == 0:
                    selected_previous = previous_middle
                if capture_offset is not None:
                    if selected_current is None or selected_previous is None:
                        raise ArithmeticError("suffix capture missed its checked phase")
                    selected = SuffixReturnSelection(
                        capture_offset,
                        selected_current,
                        selected_previous,
                        capture_offset == 0,
                    )
                    if selection is not None and selection != selected:
                        raise SuffixReturnRefused(
                            "suffix capture changed between passes"
                        )
                    selection = selected
                if reference[:demand] != inlet[:demand]:
                    raise SuffixReturnRefused("suffix projection does not return")
                if states <= initial:
                    return SuffixReturnCheck(
                        period,
                        demand,
                        quiet,
                        pass_number,
                        edges,
                        transfers,
                        cells,
                        maximum,
                        workspace_bytes,
                        selection,
                        _source_binding(inlet, period, demand, quiet),
                        len(inlet),
                    )
                for state in states:
                    if state not in initial:
                        if len(initial) >= max_states:
                            raise SuffixReturnRefused(
                                "suffix return state budget exceeded"
                            )
                        initial.add(state)
            raise SuffixReturnRefused("suffix return pass budget exceeded")
    finally:
        try:
            ledger.mark_disposed(owner)
        finally:
            if on_work is not None:
                on_work(edges, transfers, cells)


def validate_suffix_inlet(inlet: bytes, checked: SuffixReturnCheck) -> None:
    """Validate the exact source and chart sealed by the calling owner."""
    period = checked.period
    demand = checked.projected_digits
    quiet = checked.quiet_first
    if (
        type(period) is not int
        or period < 4
        or period % 4
        or type(demand) is not int
        or not 3 <= demand < len(inlet) <= 4096
        or type(quiet) is not int
        or quiet not in (0, 1)
        or not inlet[0]
        or any(digit > 9 for digit in inlet)
        or int(inlet[0] < 5) != quiet
        or checked.source_binding != _source_binding(inlet, period, demand, quiet)
    ):
        raise ValueError("suffix return source or receipt binding mismatch")


def select_suffix_return(
    ledger: ResourceLedger,
    inlet: bytes,
    checked: SuffixReturnCheck,
    *,
    offset: int,
    max_cells: int,
    on_work: Callable[[int, int, int], None] | None = None,
) -> SuffixReturnSelection:
    """Read a bounded residual of an already checked, source-bound return.

    The representative follows the same zero-exterior path checked by the
    miter. Each aperture is temporary. The physical source owner must
    authenticate the inlet, phase and width and account for retained results.
    The cyclic predecessor at the initial offset requires a prior return.
    """
    if (
        type(ledger) is not ResourceLedger
        or type(inlet) is not bytes
        or type(checked) is not SuffixReturnCheck
        or type(offset) is not int
        or offset < 0
        or offset % 2
        or type(max_cells) is not int
        or max_cells < 0
        or (on_work is not None and not callable(on_work))
    ):
        raise ValueError("invalid suffix return selection")
    validate_suffix_inlet(inlet, checked)
    period, demand, quiet = (
        checked.period,
        checked.projected_digits,
        checked.quiet_first,
    )
    residual = offset % period
    predecessor = (residual - 2) % period
    stop = max(residual, predecessor)
    current: bytes | None = inlet[:demand] if residual == 0 else None
    previous: bytes | None = inlet[:demand] if predecessor == 0 else None
    cells = transfers = 0
    context = len(inlet)
    word_bytes = getsizeof(b"") + context + 2
    owner = ledger.register("suffix-return-selection", "observer-scratch")
    try:
        with LedgerReservation(ledger, owner) as scratch:
            scratch.reserve(nodes=(8 * word_bytes + 7) // 8)
            reference = inlet
            for quartet in range(stop // 4 + 1):
                for step, phase in ((0, quiet), (2, 1 - quiet)):
                    position = 4 * quartet + step
                    if position >= stop:
                        break
                    width = context + 1 - quiet if step == 0 else context
                    charged = len(reference) + width
                    if cells + charged > max_cells:
                        raise SuffixReturnRefused(
                            "suffix selection cell budget exceeded"
                        )
                    cells += charged
                    transfers += 1
                    reference = two_tick_aperture(reference, phase, width)
                    if not reference[0] or int(reference[0] < 5) != 1 - phase:
                        raise SuffixReturnRefused(
                            "suffix selection violates its C0 phase"
                        )
                    reached = position + 2
                    if reached == residual:
                        current = reference[:demand]
                    if reached == predecessor:
                        previous = reference[:demand]
            if current is None or previous is None:
                raise ArithmeticError("suffix selection missed its checked phase")
            return SuffixReturnSelection(
                residual,
                current,
                previous,
                offset < 2 and residual == 0,
                transfers,
                cells,
                len(inlet),
            )
    finally:
        if on_work is not None:
            on_work(0, transfers, cells)
