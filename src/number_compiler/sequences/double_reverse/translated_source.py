"""Source-issued translating strips with exact physical boundary alignment."""

from __future__ import annotations

import os
from collections.abc import Iterator
from contextlib import closing
from typing import TYPE_CHECKING

from number_compiler.arithmetic.automata.padded_contacts import background_end
from number_compiler.arithmetic.automata.reflected_translation import (
    analyze_translating_strip,
    translated_source_range,
)
from number_compiler.arithmetic.automata.slp_walks import iter_symbols
from number_compiler.arithmetic.automata.staircase_ring import (
    admit_staircase_slice,
    staircase_band,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.resources.ledger import LedgerReservation
from number_compiler.resources.metric_keys import arithmetic_automata as _policy_keys
from number_compiler.resources.metric_keys import double_reverse as keys
from number_compiler.sequences.double_reverse.open_staircase import (
    DoubleOpenStaircase,
    issue_open_staircase,
)
from number_compiler.sequences.double_reverse.padded_collision import (
    PaddedContactSource,
    admit_contact_source,
    padded_band,
)
from number_compiler.sequences.double_reverse.stencil_moore import DIGIT_STENCIL_MOORE
from number_compiler.sequences.double_reverse.temporal_hashlife_borders import (
    edge_phase,
    growth_ports,
)
from number_compiler.sequences.double_reverse.temporal_hashlife_types import (
    PointedDigitStencil,
    UncertifiedPointedStencilError,
)

if TYPE_CHECKING:
    from number_compiler.sequences.double_reverse.power import DoubleReverseTerm
    from number_compiler.sequences.double_reverse.source_types import (
        DoubleReverseSource,
    )
    from number_compiler.sequences.double_reverse.temporal_hashlife import (
        DoubleReverseTemporalHashlife,
    )


def source_strip_binding(source: DoubleReverseSource) -> tuple[object, ...]:
    """Snapshot the admitted physical source and composed spatial ports."""
    contact = source.open_staircase
    front = (
        (
            contact.phase,
            contact.front.binding(),
        )
        if contact is not None
        else None
    )
    return (
        source.issuer,
        source.seed,
        source.root,
        source.translating_phase,
        source.defect_edge,
        source.padded_contact,
        source.staircase,
        front,
    )


def admit_source_strip(term: DoubleReverseTerm) -> None:
    """Issue a source-bound translation certificate, including grammar seams."""
    digits = term.source_digits
    if (
        term.generation < 16
        or term.generation % 2
        or len(digits) <= term.generation + 12
    ):
        return
    phase = edge_phase((digits[-1], digits[-2]), (digits[1], digits[0]))
    if phase is None:
        return
    first = background_end(digits, 4, len(digits) - 4)
    try:
        contact = admit_contact_source(
            digits, phase, first, term.resource_ledger, term.scratch_owner
        )
    except BlockContextBudgetExceeded:
        contact = None
    if contact is not None:
        object.__setattr__(term.source_record, "padded_contact", contact)
        term.resource_ledger.bump(_policy_keys.REFLECTED_STRIP_CONTACT_ADMISSIONS)
        return
    try:
        with term.resource_ledger.reservation(
            term.scratch_owner, entries=16, nodes=384
        ):
            front = issue_open_staircase(
                digits,
                phase,
                first,
                term.resource_ledger,
                term.scratch_owner,
                source=term.seed,
            )
    except BlockContextBudgetExceeded:
        front = None
    if front is not None:
        object.__setattr__(term.source_record, "open_staircase", front)
        term.resource_ledger.bump(
            _policy_keys.REFLECTED_STRIP_FRONT_SOURCE_DIGITS, first - 4
        )
        term.resource_ledger.bump(_policy_keys.REFLECTED_STRIP_FRONT_ADMISSIONS)
        return
    staircase = admit_staircase_slice(
        digits, 4, len(digits) - 4, phase, term.resource_ledger
    )
    if staircase is not None:
        object.__setattr__(term.source_record, "staircase", staircase)
        term.resource_ledger.bump(_policy_keys.REFLECTED_STRIP_STAIRCASE_ADMISSIONS)
        return
    try:
        result = analyze_translating_strip(
            term.source_arena,
            term.source_record.root,
            2,
            3,
            len(digits) - 3,
            term.resource_ledger,
            term.scratch_owner,
        )
    except BlockContextBudgetExceeded:
        term.resource_ledger.bump(_policy_keys.REFLECTED_STRIP_GUARD_BUDGET_REFUSALS)
        return
    if result.translates:
        object.__setattr__(term.source_record, "translating_phase", phase)
    elif result.first_bad is not None and result.last_bad is not None:
        from .defect_source import issue_defect_edge

        receipt = issue_defect_edge(
            term, phase, result.first_bad + 3, result.last_bad + 3
        )
        if receipt is not None:
            object.__setattr__(term.source_record, "defect_edge", receipt)


def certified_power_strip(
    engine: DoubleReverseTemporalHashlife, root: int, steps: int
) -> bool:
    """Certify the exact local translation and each source grammar join."""
    width = engine.arena.nodes[root].length
    if steps < 16 or width < 8 * steps + 8:
        return False
    try:
        result = analyze_translating_strip(
            engine.arena, root, 2, 3, width - 3, engine.ledger, engine.scratch_owner
        )
    except BlockContextBudgetExceeded:
        engine.ledger.bump(_policy_keys.REFLECTED_STRIP_GUARD_BUDGET_REFUSALS)
        return False
    return result.translates


def translated_power_tile(
    engine: DoubleReverseTemporalHashlife,
    root: int,
    steps: int,
    offset: int,
    certified: bool,
) -> int | None:
    """Issue a whole centered cone directly from its translating source range."""
    width = engine.arena.nodes[root].length
    if not certified or offset - 2 * steps < 4 or offset + 2 * steps > width - 4:
        return None
    # The F^steps output tile at this offset is the source interval
    # [offset, offset + 2*steps). Its complete causal halo is protected.
    engine.ledger.bump(keys.DOUBLE_REVERSE_TRANSLATED_WHOLE_TILE_HITS)
    engine.ledger.bump(keys.DOUBLE_REVERSE_TRANSLATED_WHOLE_TILE_DIGITS, 2 * steps)
    return engine.part(root, offset, offset + 2 * steps)


def _source_cut(
    term: DoubleReverseTerm, start: int, count: int
) -> tuple[int, int, tuple[int, ...], bool] | None:
    phase = term.source_record.translating_phase
    if phase is None:
        receipt = term.source_record.defect_edge
        if receipt is None:
            return None
        phase, low, width, pair = receipt
        offset = start - low
        if offset < 0 or offset + count > 2:
            return None
        return phase, width, (pair % 10, pair // 10)[offset : offset + count], True

    pairs = term.generation // 2
    source_width = len(term.source_digits)
    left, right = growth_ports(phase, pairs)
    width = source_width + left + right
    if term.source_adapter.width_bits(width) > term.max_state_bits:
        return None
    # The checked C0 growth ports locate the final physical LSD in the
    # original MSD chart. The translated coefficient is h columns farther
    # into the original word, providing its radius-one cone fits that strip.
    chart = source_width + right - 1 - start
    interval = translated_source_range(
        chart - count + 1, chart, pairs, 4, source_width - 4
    )
    if interval is None:
        return None
    lo, hi = interval
    return (
        phase,
        width,
        term.source_digits[source_width - hi : source_width - lo],
        False,
    )


def translated_stencil(
    term: DoubleReverseTerm, position: int
) -> PointedDigitStencil | None:
    """Read a point while the source-issued transfer covers its physical cut."""
    protected = _padded_source_cut(term, position, 1)
    if protected is not None:
        phase, width, (digit,) = protected
        _record_padded_hit(term, band=False)
        return _issued_stencil(term, position, phase, width, digit)
    result = _source_cut(term, position, 1)
    if result is None:
        return None
    phase, width, (digit,), defect = result
    term.resource_ledger.bump(
        _policy_keys.REFLECTED_STRIP_DEFECT_HITS
        if defect
        else _policy_keys.REFLECTED_STRIP_DIGIT_HITS
    )
    return _issued_stencil(term, position, phase, width, digit)


def _issued_stencil(
    term: DoubleReverseTerm, position: int, phase: int, width: int, digit: int
) -> PointedDigitStencil:
    source = term.source_adapter.temporal_hashlife.scoped_handle(
        term.source_record.root
    )
    return PointedDigitStencil(
        source,
        term.generation // 2,
        phase,
        (phase + term.generation) % 4,
        width,
        width - position - 1,
        digit,
        int(digit >= 5),
        digit % 5,
        DIGIT_STENCIL_MOORE["joint"].classes[digit],
    )


def translated_band(
    term: DoubleReverseTerm, start: int, count: int
) -> tuple[int, ...] | None:
    """Read the whole demanded band ahead of child or endpoint construction."""
    protected = _padded_source_cut(term, start, count)
    if protected is not None:
        _, _, digits = protected
        term.source_adapter.temporal_hashlife.scoped_handle(term.source_record.root)
        _record_padded_hit(term, band=True)
        term.resource_ledger.bump(_policy_keys.REFLECTED_STRIP_BAND_DIGITS, count)
        return digits
    result = _source_cut(term, start, count)
    if result is None:
        return None
    _, _, digits, defect = result
    term.source_adapter.temporal_hashlife.scoped_handle(term.source_record.root)
    term.resource_ledger.bump(
        _policy_keys.REFLECTED_STRIP_DEFECT_BAND_HITS
        if defect
        else _policy_keys.REFLECTED_STRIP_BAND_HITS
    )
    term.resource_ledger.bump(_policy_keys.REFLECTED_STRIP_BAND_DIGITS, count)
    return digits


def _record_padded_hit(term: DoubleReverseTerm, *, band: bool) -> None:
    if term.source_record.padded_contact is not None:
        digit_key = _policy_keys.REFLECTED_STRIP_CONTACT_DIGIT_HITS
        band_key = _policy_keys.REFLECTED_STRIP_CONTACT_BAND_HITS
    elif term.source_record.open_staircase is not None:
        digit_key = _policy_keys.REFLECTED_STRIP_FRONT_DIGIT_HITS
        band_key = _policy_keys.REFLECTED_STRIP_FRONT_BAND_HITS
    else:
        digit_key = _policy_keys.REFLECTED_STRIP_STAIRCASE_DIGIT_HITS
        band_key = _policy_keys.REFLECTED_STRIP_STAIRCASE_BAND_HITS
    term.resource_ledger.bump(band_key if band else digit_key)


def _padded_source_cut(
    term: DoubleReverseTerm, start: int, count: int
) -> tuple[int, int, tuple[int, ...]] | None:
    source = (
        term.source_record.padded_contact
        or term.source_record.open_staircase
        or term.source_record.staircase
    )
    if source is None:
        return None
    pairs = term.generation // 2
    before = len(term.source_digits)
    left, right = growth_ports(source.phase, pairs)
    width = before + left + right
    # The physical coordinate before the right births is start - right.
    # G shifts the units-first stencil by one column per centered update.
    # Its complete input interval is therefore [raw - 2*pairs, raw + count).
    raw = start - right + pairs
    if (
        raw - 2 * pairs < 4
        or raw + count > before - 4
        or term.source_adapter.width_bits(width) > term.max_state_bits
    ):
        return None
    work = (
        160 if isinstance(source, (PaddedContactSource, DoubleOpenStaircase)) else 30
    ) + count
    digits: tuple[int, ...] | None
    try:
        with term.resource_ledger.reservation(
            term.scratch_owner, entries=work, nodes=work
        ):
            if isinstance(source, PaddedContactSource):
                digits = padded_band(source, pairs, raw, count, term.resource_ledger)
            elif isinstance(source, DoubleOpenStaircase):
                digits = source.read(pairs, raw, count, term.resource_ledger)
            else:
                digits = staircase_band(source, pairs, raw, count, term.resource_ledger)
    except BlockContextBudgetExceeded:
        return None
    if digits is None:
        return None
    return source.phase, width, digits


def read_digit_band(term: DoubleReverseTerm, start: int, count: int) -> tuple[int, ...]:
    """Return the requested physical digits in units-first order."""
    start = require_integer(start, "digit coordinate", 0)
    count = require_integer(count, "digit band width", 1, term.max_state_bits)
    term.validate_source_binding()
    result = translated_band(term, start, count)
    if result is not None:
        return result
    result = _shared_pointed_band(term, start, count)
    if result is not None:
        return result
    return tuple(_iter_fallback_band(term, start, count))


def _shared_pointed_band(
    term: DoubleReverseTerm, start: int, count: int
) -> tuple[int, ...] | None:
    """Use the existing short pointed cone before independent cell reads."""
    ledger = term.resource_ledger
    if (
        not 2 <= count <= 36
        or term.generation < 6
        or term.source_record.has_guarded_band
        or (term.seed == 196 and start < 4)
        or ledger.max_nodes is not None
        or ledger.max_cache_entries is not None
        or term.issued_completed_endpoint_root() is not None
    ):
        return None
    try:
        _, source = term.prepare_bank_source(max_prefix=min(32, term.generation - 2))
    except UncertifiedPointedStencilError:
        return None
    steps, width = source.f_steps, source.width_out
    # Leave the existing four-tick digit action in charge of these cells.
    if steps == 2:
        return None
    stop = start + count
    if stop > width:
        raise IndexError(max(start, width))
    if count <= 18:
        return source.engine.pointed_window(
            source.root, steps, source.phase, width - stop, count
        )[::-1]
    # Preserve LSD-first request order while sharing at most two bounded
    # source cones. Each owner call retains its own phase and halo checks.
    with ledger.reservation(term.scratch_owner, entries=count, nodes=count):
        digits: list[int] = []
        for offset in range(0, count, 18):
            size = min(18, count - offset)
            section = source.engine.pointed_window(
                source.root, steps, source.phase, width - start - offset - size, size
            )
            digits.extend(reversed(section))
        return tuple(digits)


def _iter_fallback_band(
    term: DoubleReverseTerm, start: int, count: int
) -> Iterator[int]:
    """Preserve exact point fallbacks until an authenticated image is ready."""
    stop = start + count
    for position in range(start, stop):
        # Preserve the dedicated seed-196 low-digit projection.
        root = (
            None
            if term.seed == 196 and position < 4
            else term.issued_completed_endpoint_root()
        )
        if root is None:
            yield term.digit(position)
            continue
        arena = term.source_adapter.arena
        width = arena.nodes[root].length
        if stop > width:
            raise IndexError(max(position, width))
        with closing(
            iter_symbols(
                arena,
                root,
                begin=width - stop,
                end=width - position,
                reverse=True,
                ledger=term.resource_ledger,
                owner=term.scratch_owner,
                check_open=term.check_open,
            )
        ) as digits:
            yield from digits
        return


def dispatch_digit_band(
    term: DoubleReverseTerm, start: int, count: int, scratch_owner: int
) -> tuple[int, ...]:
    """Use a registered certified cut for a funded single-digit request."""
    seed = term.seed
    if (
        count == 1
        and (
            (
                seed == 1
                and term.generation >= 2224
                and os.environ.get("NUMBER_COMPILER_ENABLE_SEED1_CUT109") == "1"
            )
            or (
                seed in (89, 196)
                and term.generation >= (3005 if seed == 196 else 3006)
                and os.environ.get("NUMBER_COMPILER_ENABLE_SEED196_RAIL") == "1"
            )
        )
        and term.estimated_bit_length <= term.max_state_bits
    ):
        term.validate_source_binding()
        start = require_integer(start, "digit coordinate", 0)
        require_integer(count, "digit band width", 1, term.max_state_bits)
        observed = _registered_digit(seed, term.generation, start)
        if observed is not None:
            with LedgerReservation(term.resource_ledger, scratch_owner) as scratch:
                scratch.reserve(entries=1, nodes=1)
                return (observed,)
    return read_digit_band(term, start, count)


def _registered_digit(seed: int, tick: int, position: int) -> int | None:
    if seed == 1:
        from .certified_rail_guard import load_registered

        first = load_registered()
        return None if first is None else first.lookup(seed, tick, position)

    from .certified_seed196_rail import load_registered as load_seed196_rail

    for cut in (151, 152):
        rail = load_seed196_rail(cut)
        if rail is not None:
            digit = rail.lookup(seed, tick, position)
            if digit is not None:
                return digit
    return None
