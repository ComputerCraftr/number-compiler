"""First-positive palindrome summaries over adjacent, exact Q19 spans."""

from __future__ import annotations

from os import getenv
from typing import TYPE_CHECKING, Final

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields.radix import digits_lsd
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.process_cache import (
    MISSING,
    CacheLease,
    get_process_cache,
)
from number_compiler.sequences.reverse_add.carry_boundary.temporal_port_quotient import (
    decimal_width_upper_bound,
    q19_transition_scratch_nodes,
)
from number_compiler.sequences.reverse_add.execution.q19_broadword_publisher import (
    PackedQ19,
)

if TYPE_CHECKING:
    from number_compiler.sequences.reverse_add.execution.power import (
        ReverseAddPoweredTerm,
    )

_EVENT_CACHE_KIND: Final[str] = "q19-first-palindrome-v1"
_ISSUER = object()
_LEAF_TICKS = 16
DEFAULT_EVENT_STEP_BUDGET = 4096
_COMPLEMENTARY_MIN_HORIZON = 16


# A positive offset settles a hit. Only complete absence carries a successor.
_Coverage = int | PackedQ19


def scan_palindrome_span(source: PackedQ19, span: int) -> _Coverage:
    """Return the first positive hit or the full Q19 endpoint after an absent span."""
    if type(span) is not int or span < 0:
        raise ValueError("invalid palindrome span")
    frame = source
    for offset in range(1, span + 1):
        if frame.next_is_palindrome():
            return offset
        frame, _ = frame.advance()
    return frame


def _published(lease: CacheLease, source: PackedQ19, span: int) -> _Coverage | None:
    value = lease.get_issued((source.pairs, source.count, source.center, span), _ISSUER)
    if value is MISSING:
        return None
    if type(value) is int and 1 <= value <= span:
        return value
    return PackedQ19.from_record(value)


def _resolve(lease: CacheLease, source: PackedQ19, horizon: int) -> _Coverage:
    # The explicit stack visits the right child only after left absence. It
    # never discovers either child of an already-published parent.
    work: list[tuple[PackedQ19, int, int]] = [(source, horizon, 0)]
    result: _Coverage = source
    while work:
        frame, span, phase = work.pop()
        half = span // 2
        if phase == 0:
            found = _published(lease, frame, span)
            if found is not None:
                result = found
                continue
            if span > _LEAF_TICKS:
                work.append((frame, span, 1))
                work.append((frame, half, 0))
                continue
            result = scan_palindrome_span(frame, span)
        elif phase == 1 and isinstance(result, PackedQ19):
            work.append((frame, span, 2))
            work.append((result, span - half, 0))
            continue
        elif phase == 2 and isinstance(result, int):
            result += half
        lease.put_issued(
            (frame.pairs, frame.count, frame.center, span),
            result
            if isinstance(result, int)
            else (result.pairs, result.count, result.center),
            _ISSUER,
        )
    return result


def earliest_palindrome(
    source: PackedQ19, horizon: int, *, shared_cache: bool
) -> int | None:
    if type(horizon) is not int or horizon < 0:
        raise ValueError("invalid palindrome horizon")
    if not shared_cache or horizon <= _LEAF_TICKS:
        result = scan_palindrome_span(source, horizon)
    else:
        with get_process_cache().acquire(
            "reverse-add", _EVENT_CACHE_KIND, (10,)
        ) as lease:
            result = _resolve(lease, source, horizon)
    return result if isinstance(result, int) else None


def _complementary_integer_equal(seed: int, n: int) -> bool:
    base: int = 0
    ones = expected = 0
    try:
        base = int(10**n)
        ones = (base - 1) // 9
        expected = (((base - 1) * base + ones) * base + ones) * base + 7 * ones
        return seed == expected
    finally:
        # Tracebacks can retain this frame after arithmetic raises. Drop its
        # large locals before the caller releases their ledger reservation.
        base = ones = expected = 0


def _complementary_source_absent(
    seed: int, horizon: int, ledger: ResourceLedger, owner: int
) -> bool:
    """Check a source-bound complementary run through its proved horizon.

    The bit-length estimate is only a candidate: an inaccurate estimate or
    insufficient extra workspace leaves the existing physical search in charge.
    The suffix check is a rejection filter; complete integer equality admits.
    """
    if horizon < _COMPLEMENTARY_MIN_HORIZON or seed % 1000 != 777:
        return False
    n = (seed.bit_length() * 752_575 + 5_000_000) // 10_000_000
    if n < 2 * _COMPLEMENTARY_MIN_HORIZON or horizon > n // 2:
        return False
    # 10**n < 2**(4*n); every explicit Horner value is < 2**(16*n+8).
    # Charge twelve such integer payloads in aggregate 64-bit limb units. This
    # is a logical payload bound, not a measurement of interpreter overhead;
    # the caller already owns the seed. It applies even to a rejected guess.
    nodes = (12 * (16 * n + 8) + 63) // 64
    try:
        ledger.reserve(owner, nodes=nodes)
    except BlockContextBudgetExceeded:
        return False
    try:
        return _complementary_integer_equal(seed, n)
    finally:
        ledger.release(owner, nodes=nodes)


def search_physical_prefix(
    seed: int, horizon: int, ledger: ResourceLedger, *, shared_cache: bool
) -> int | None:
    """Search an admitted decimal source within the event budget."""
    if horizon == 0:
        return None
    covered = min(horizon, DEFAULT_EVENT_STEP_BUDGET)
    owner = ledger.register("reverse-palindrome-search", "scratch")
    with ledger.reservation(
        owner,
        nodes=q19_transition_scratch_nodes(
            decimal_width_upper_bound(seed) + covered + 1
        ),
    ):
        if horizon == covered and _complementary_source_absent(
            seed, horizon, ledger, owner
        ):
            return None
        frame = PackedQ19.from_digits(digits_lsd(seed, 10))
        hit = earliest_palindrome(frame, covered, shared_cache=shared_cache)
    if hit is None and covered < horizon:
        from number_compiler.arithmetic.contracts.unresolved_term import (
            UnresolvedSequenceTerm,
        )

        raise UnresolvedSequenceTerm(
            horizon,
            covered,
            "decimal-q19-first-palindrome",
            "palindrome search reached its bounded physical prefix",
        )
    return hit


def search_original_source(
    term: ReverseAddPoweredTerm, horizon: int, *, shared_cache: bool
) -> int | None:
    """Use only an issued mismatch at every positive offset to exclude a hit."""
    ledger = term.resource_ledger
    if (
        min(horizon, DEFAULT_EVENT_STEP_BUDGET) >= 2
        and term.published_workspace is not None
    ):
        owner = term.source_workspace().published_q19_source_owner()
        if owner is not None:
            if owner.ledger is not ledger:
                raise ValueError("palindrome source owner binding changed")
            ledger.check_capacity()
            if owner.admits_inverse_birth(owner.initial):
                # Outer sum 18 gives 1 and 8, then the reset gives all nines.
                return 2
    if (
        4 <= horizon <= min(1024, DEFAULT_EVENT_STEP_BUDGET)
        and horizon % 2 == 0
        and getenv("NUMBER_COMPILER_ENABLE_Q19_PHASE_DIAGONAL") == "1"
        and ledger.max_nodes is None
        and ledger.max_cache_entries is None
        and term.seed % 10 == 8
    ):
        from number_compiler.arithmetic.carry.native_reverse_actions import (
            phase_diagonal_available,
        )
        from number_compiler.sequences.reverse_add.admission.q19_border_control import (
            BoundaryControlNotAuthorized,
        )

        if not phase_diagonal_available():
            return search_physical_prefix(
                term.seed, horizon, ledger, shared_cache=shared_cache
            )
        workspace = term.source_workspace()
        source = workspace.actions.source(workspace.source)
        if len(source.digits) >= 5 and source.digits[-1] == 9:
            owner = workspace.adapter.q19_output_owner(source)
            workspace.register_source_payload_audit_contract()
            try:
                cert = owner.certify_border_growth(owner.initial, steps=horizon)
            except (BoundaryControlNotAuthorized, BlockContextBudgetExceeded):
                pass
            else:
                cert.validate(owner, owner.initial)
                if len(cert.outer_pairs) == horizon + 1 and all(
                    pair is not None and pair[0] != pair[1]
                    for pair in cert.outer_pairs[1:]
                ):
                    return None
    return search_physical_prefix(term.seed, horizon, ledger, shared_cache=shared_cache)
