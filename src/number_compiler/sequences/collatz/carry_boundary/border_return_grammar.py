"""Exact physical 6305 border-return actions, with explicit 8/9 exit ports.

A 3-ending source ``10*q+3`` has the source-certified return

    3 -> 0^(j+1) -> 5 -> 6 -> (3 or 8)

where ``3*q+1 = 2**j*u`` with odd ``u``.  The entire normalized
action is ``1 0**j 1``.  Its ``j+2`` normalized symbols contain two
odd symbols, so the physical action costs ``j+4`` ticks.  In physical
time, ``T**(j+2)(x) = 5*u``; two more ticks reach ``(15*u+1)//2``.
The upper border ``u mod 4`` decides whether
the resulting integer ends in 3 again; ``u mod 8`` separates 8->4 from
8->9.  Neither the zero tail nor the odd half-steps are replayed.

This is an exact finite, source-bound *sequence of returns*. It does not
assume an indefinitely periodic border grammar or convergence for any source.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field
from typing import TYPE_CHECKING, Final

from number_compiler.arithmetic.fields.blank_ledger import BlankLedger
from number_compiler.arithmetic.fields.two_adic import v2_positive
from number_compiler.hashlife.interfaces.border_macros import BorderWireValue
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import collatz as _collatz_keys
from number_compiler.sequences.collatz.carry_boundary.border_carry_cylinder import (
    next_6305_upper_numerator,
)
from number_compiler.sequences.collatz.carry_boundary.border_harmonic_ring import (
    ConstantTail6305Ring,
    PeriodicTail6305Ring,
    ZeroTailFreeBorderRing,
)
from number_compiler.sequences.collatz.carry_boundary.border_identity import (
    BorderEntryPort,
    BorderExitPort,
    BoundaryPathKind,
    GuardedBorderPath,
    border_return_path,
)
from number_compiler.sequences.collatz.carry_boundary.dyadic_terminal_cocycle import (
    DyadicTerminalFieldAction,
)

if TYPE_CHECKING:
    from number_compiler.sequences.collatz.carry_boundary.joint_radix_border import (
        JointRadix6Source,
    )
    from number_compiler.sequences.collatz.carry_boundary.mahler_joint_carry import (
        MahlerFutureCarryPort,
    )
    from number_compiler.sequences.collatz.carry_boundary.position_cycle_harmonics import (
        PositionHarmonicSpectrum,
    )
    from number_compiler.sequences.collatz.carry_boundary.temporal_f5_observer import (
        CollatzF5AffineAction,
    )

COLLATZ_BORDER_RETURN_ACTION_TAG: Final[str] = "collatz-border-return-v1"

_ISSUER = object()
_MAX_RETURNS_PER_ACTION = 64


@dataclass(frozen=True, slots=True, init=False)
class BorderReturnMacro:
    """Sealed, composable 6305 return program, including upper exit guard."""

    identity: GuardedBorderPath
    source: int
    endpoint: int
    physical_ticks: int
    odd_symbols: int
    fields: DyadicTerminalFieldAction
    width_blank: BlankLedger
    parts: tuple[tuple[int, int], ...]
    zero_tails: tuple[int, ...]
    returns: int
    entry_port: BorderEntryPort
    exit_port: BorderExitPort
    _binding: tuple[object, ...] = field(repr=False, compare=False)
    _issuer: object = field(repr=False, compare=False)

    def __init__(self) -> None:
        raise TypeError("border-return macros require an exact source admission")

    @property
    def normalized_symbols(self) -> int:
        return self.fields.steps

    @property
    def repetitions(self) -> int:
        return len(self.zero_tails)

    @property
    def return_physical_ticks(self) -> tuple[int, ...]:
        """Physical duration of each completed 3-border segment."""
        return tuple(tail + 4 for tail in self.zero_tails)

    @property
    def return_normalized_steps(self) -> tuple[int, ...]:
        """Normalized duration of each completed 3-border segment."""
        return tuple(tail + 2 for tail in self.zero_tails)

    @property
    def maximum_repetitions(self) -> int:
        """Return the finite program cap, not a future convergence bound."""
        return _MAX_RETURNS_PER_ACTION

    def matches_binding(self, expected: tuple[object, ...]) -> bool:
        """Check the issuer-held structural binding without exposing its seal."""
        return self._binding == expected

    def demanded_position_harmonics(
        self,
        radix: int,
        position: int,
        *,
        walsh64: bool = False,
    ) -> PositionHarmonicSpectrum:
        """Read exact source-bound seam harmonics without expanding fixed powers."""
        from number_compiler.sequences.collatz.carry_boundary.border_macro_harmonics import (
            demanded_position_harmonics,
        )

        return demanded_position_harmonics(self, radix, position, walsh64=walsh64)

    def f5_action(self) -> CollatzF5AffineAction:
        from number_compiler.sequences.collatz.carry_boundary.temporal_f5_observer import (
            project_dyadic_fields_f5,
        )

        return project_dyadic_fields_f5(self.fields)

    def structural_payload(self) -> tuple[BorderWireValue, ...]:
        """Structural immutable values only; never publish action objects."""
        fields = self.fields
        return (
            COLLATZ_BORDER_RETURN_ACTION_TAG,
            self.identity.structural_key(),
            self.source,
            self.endpoint,
            self.physical_ticks,
            self.odd_symbols,
            fields.steps,
            fields.gain,
            fields.offset,
            fields.sum_gain,
            fields.sum_offset,
            fields.previous_gain,
            fields.previous_offset,
            *self.width_blank.as_tuple(),
            self.parts,
            self.zero_tails,
            self.returns,
            self.entry_port.value,
            self.exit_port.value,
        )

    def observation(self) -> dict[str, object]:
        return {
            "border": self.identity.observation(run_parameters=self.zero_tails),
            "source": self.source,
            "endpoint": self.endpoint,
            "physical_ticks": self.physical_ticks,
            "normalized_symbols": self.normalized_symbols,
            "odd_symbols": self.odd_symbols,
            "zero_tail_valuations": self.zero_tails,
            "return_forced_decimal_carry": {
                "source_units": 3,
                "product_units": 0,
                "carry_into_next_decimal_position": 1,
            },
            "return_radial_scale": {
                "growths": 2 * len(self.zero_tails),
                "halvings": sum(self.zero_tails) + 2 * len(self.zero_tails),
                "scope": "completed 6305 returns; entry and exit are separate",
            },
            "return_affine_binary_corrections": tuple(
                2 if exponent == 0 else 1 for exponent in self.zero_tails
            ),
            "return_physical_ticks": self.return_physical_ticks,
            "return_normalized_steps": self.return_normalized_steps,
            "return_clock_scope": (
                "per completed 3-to-3/8 segment; macro totals also include "
                "any entry and 8/9 exit actions"
            ),
            "completed_returns": self.returns,
            "entry_port": self.entry_port.value,
            "exit_port": self.exit_port.value,
            "completed_final_division": True,
            "scope": "authenticated 6305 return/exit graph, not a universal future ID",
        }


def _append_parity_run(runs: list[tuple[int, int]], bit: int, count: int) -> None:
    """Coalesce a bounded provenance run while preserving its exact tick count."""
    if runs and runs[-1][0] == bit:
        previous_bit, previous_count = runs[-1]
        runs[-1] = previous_bit, previous_count + count
    else:
        runs.append((bit, count))


def validate_border_return_macro(macro: BorderReturnMacro) -> None:
    """Reject foreign and changed macro payloads, including border provenance."""
    if (
        type(macro) is not BorderReturnMacro
        or getattr(macro, "_issuer", None) is not _ISSUER
    ):
        raise ValueError("border-return macro has no producer authority")
    binding = (
        macro.identity,
        macro.source,
        macro.endpoint,
        macro.physical_ticks,
        macro.odd_symbols,
        macro.fields,
        macro.width_blank,
        macro.parts,
        macro.zero_tails,
        macro.returns,
        macro.entry_port,
        macro.exit_port,
    )
    if (
        not macro.matches_binding(binding)
        or type(macro.identity) is not GuardedBorderPath
        or macro.identity.kind is not BoundaryPathKind.THREE_BORDER_RETURN
        or macro.identity.entry_digit != macro.entry_port.value
        or macro.identity.exit_digit != macro.endpoint % 10
        or macro.source <= 0
        or macro.endpoint <= 0
        or not macro.zero_tails
        or len(macro.zero_tails) > _MAX_RETURNS_PER_ACTION
        or not 0 <= macro.returns <= len(macro.zero_tails)
        or type(macro.fields) is not DyadicTerminalFieldAction
        or not macro.fields.producer_issued
        or type(macro.width_blank) is not BlankLedger
        or macro.fields.steps + macro.odd_symbols != macro.physical_ticks
        or sum(macro.return_physical_ticks) > macro.physical_ticks
        or sum(macro.return_normalized_steps) > macro.fields.steps
        or macro.fields.endpoint(macro.source) != macro.endpoint
        or sum(length for _, length in macro.parts) != macro.fields.steps
        or sum(length for bit, length in macro.parts if bit) != macro.odd_symbols
        or macro.parts[0][0] != macro.source & 1
        or macro.width_blank.delta
        != macro.endpoint.bit_length() - macro.source.bit_length()
    ):
        raise ValueError("border-return macro differs from its authenticated program")


def select_border_return_macro(
    source: int,
    available_physical_ticks: int,
    *,
    max_returns: int = _MAX_RETURNS_PER_ACTION,
    minimum_useful_physical_ticks: int = 0,
    preflight: Callable[[int], None] | None = None,
    ledger: ResourceLedger | None = None,
    radix_state: JointRadix6Source | None = None,
    future_carry_port: MahlerFutureCarryPort | None = None,
) -> BorderReturnMacro | None:
    """Produce one complete source-closed port action without scalar Collatz replay.

    A finite number of *border* tests may be necessary; each test is a
    valuation and residue on the exact upper coordinate, not a scan of the
    zero tail.  No preview or default modular clock authorizes an exit.
    """
    from number_compiler.sequences.collatz.carry_boundary.joint_radix_border import (
        JointRadix6Source,
    )

    if type(source) is not int or source <= 0:
        raise ValueError("Collatz border source must be a positive integer")
    if type(available_physical_ticks) is not int or available_physical_ticks < 0:
        raise ValueError("Collatz border request needs a nonnegative tick budget")
    if type(max_returns) is not int or not 1 <= max_returns <= _MAX_RETURNS_PER_ACTION:
        raise ValueError("border return bound must be between 1 and 64")
    if (
        type(minimum_useful_physical_ticks) is not int
        or minimum_useful_physical_ticks < 0
    ):
        raise ValueError("minimum useful physical ticks must be a nonnegative integer")
    state = (
        radix_state
        if radix_state is not None
        else JointRadix6Source.from_source(source)
    )
    if type(state) is not JointRadix6Source:
        raise TypeError("border-return selector requires a radix-6 source state")
    state.require_source(source)
    if future_carry_port is not None:
        from number_compiler.sequences.collatz.carry_boundary.mahler_joint_carry import (
            MahlerFutureCarryPort,
        )

        if type(future_carry_port) is not MahlerFutureCarryPort:
            raise TypeError("foreign future Mahler carry port")
        # Validate and consume the explicitly demanded ordered source seam
        # before any whole-ring shortcut can advance past it.
        source_carry = future_carry_port.first_6305_carry(source)
    else:
        source_carry = None

    if ledger is not None:
        ledger.bump(_collatz_keys.COLLATZ_PHYSICAL_BORDER_RETURN_CANDIDATE_CHECKS)

    def account_operands(*values: int) -> None:
        if ledger is not None:
            ledger.bump(
                _collatz_keys.COLLATZ_PHYSICAL_BORDER_RETURN_CANDIDATE_OPERAND_BITS,
                sum(value.bit_length() for value in values),
            )

    def account_field_composition(
        first: DyadicTerminalFieldAction, second: DyadicTerminalFieldAction
    ) -> None:
        """Charge the coefficient operands of one actual affine composition."""
        account_operands(*first.coefficient_snapshot(), *second.coefficient_snapshot())

    def compose_fields(
        first: DyadicTerminalFieldAction, second: DyadicTerminalFieldAction
    ) -> DyadicTerminalFieldAction:
        if first.steps and second.steps:
            account_field_composition(first, second)
        return first.then(second)

    def account_power(base: int, exponent: int, result: int) -> None:
        """Charge the exact operands of a constructed integer power."""
        account_operands(base, exponent, result)

    def record_refusal() -> None:
        if ledger is not None:
            ledger.bump(_collatz_keys.COLLATZ_PHYSICAL_BORDER_RETURN_CANDIDATE_REFUSALS)

    def below_minimum(candidate_ticks: int) -> bool:
        """Reject only strictly shorter candidates; ties remain admissible."""
        account_operands(candidate_ticks, minimum_useful_physical_ticks)
        if ledger is not None:
            ledger.bump(
                _collatz_keys.COLLATZ_PHYSICAL_BORDER_RETURN_CANDIDATE_THRESHOLD_COMPARISONS
            )
        if candidate_ticks >= minimum_useful_physical_ticks:
            return False
        record_refusal()
        if ledger is not None:
            ledger.bump(
                _collatz_keys.COLLATZ_PHYSICAL_BORDER_RETURN_CANDIDATE_THRESHOLD_REFUSALS
            )
        return True

    account_operands(source, available_physical_ticks)
    # No admitted macro can outlast the caller's physical horizon.  Use this
    # cheap upper bound before residue/valuation classification and before any
    # preflight or powered-action construction.  Equality is deliberately kept:
    # `minimum_useful_physical_ticks` is inclusive and preserves tie behavior.
    if below_minimum(available_physical_ticks):
        if ledger is not None:
            ledger.bump(
                _collatz_keys.COLLATZ_PHYSICAL_BORDER_RETURN_CANDIDATE_EXTENT_BOUND_REFUSALS
            )
        return None
    if available_physical_ticks < 4:
        record_refusal()
        return None
    if state.decimal_residue(10) not in (0, 3, 5) and state.decimal_residue(20) != 6:
        record_refusal()
        return None

    runs: list[tuple[int, int]] = []
    # The legacy published runs stay bounded/explicit for provenance. Keep a
    # *separate* compressed action DAG for temporal composition: bulk powers
    # must not be expanded and built a second time at final publication.
    action_fragments: list[DyadicTerminalFieldAction | tuple[int, int]] = []
    tails: list[int] = []
    current = source
    budget = available_physical_ticks
    physical = 0
    normalized = 0
    returns = 0
    width = BlankLedger()
    entry = (
        BorderEntryPort.DIGIT_THREE
        if state.decimal_residue(10) == 3
        else (
            BorderEntryPort.DIGIT_SIX
            if state.decimal_residue(20) == 6
            else BorderEntryPort.DIGIT_FIVE
            if state.decimal_residue(10) == 5
            else BorderEntryPort.DIGIT_ZERO
        )
    )
    exit_port = BorderExitPort.UNRESOLVED
    final_threshold_admitted = False

    def append(bit: int, count: int, target: int, *, lower: int, upper: int) -> None:
        nonlocal current, budget, physical, normalized, width, state
        if count <= 0:
            return
        ticks = count * (2 if bit else 1)
        if budget < ticks:
            raise AssertionError("border admission exceeded its physical clock")
        _append_parity_run(runs, bit, count)
        action_fragments.append((bit, count))
        before_width = current.bit_length()
        after_width = target.bit_length()
        width = width.then(
            BlankLedger(
                after_width - before_width, lower - before_width, upper - before_width
            )
        )
        state = state.after_normalized(bit, count, target)
        current = target
        budget -= ticks
        physical += ticks
        normalized += count

    def preflight_additional_steps(additional_steps: int) -> None:
        if preflight is not None:
            preflight(sum(count for _, count in runs) + additional_steps)

    def append_constant_tail_bulk(ring: ConstantTail6305Ring, copies: int) -> None:
        """Emit one certified affine power for a constant-tail mixed 6305 band.

        The named ring is monotone in its source: for a repeated j-word,
        *each physical intermediate* is increasing as a function of the
        return source. The return sources themselves are monotone, so their
        first and last copies suffice to certify all physical width extrema.
        Metadata parity runs are retained at the existing bounded <=64
        return horizon; arithmetic, valuations and F5 are powered once.
        """
        nonlocal current, budget, physical, normalized, width, state
        if copies < 2 or not ring.admits(copies) or ring.source != current:
            raise AssertionError("mixed ring has no source-closed repetition")
        j = ring.tail
        duration = copies * (j + 4)
        if duration > budget or len(tails) + copies > max_returns:
            raise AssertionError("mixed ring exceeded a source-bound clock")
        preflight_additional_steps(copies * ring.steps)
        source_start = current
        one = DyadicTerminalFieldAction.one_run(1)
        zero = DyadicTerminalFieldAction.zero_run(j)
        account_operands(*one.coefficient_snapshot(), *zero.coefficient_snapshot())
        motif = compose_fields(compose_fields(one, zero), one)
        action = motif.power(copies, on_compose=account_field_composition)
        target = ring.endpoint(copies, on_power=account_power)
        if not action.certifies(current) or action.endpoint(current) != target:
            raise AssertionError("mixed ring lost the authenticated parity cylinder")
        last_source = ring.endpoint(copies - 1, on_power=account_power)
        lows: list[int] = []
        highs: list[int] = []
        for boundary_source in (current, last_source):
            upper = 3 * ((boundary_source - 3) // 10) + 1
            if v2_positive(upper) != j:
                raise AssertionError("constant-tail ring lost its border valuation")
            odd = upper >> j
            # Physical step extrema: initial source, 3x+1, odd half,
            # entire zero tail (5u), 15u+1, completed odd half.
            raw_first = 3 * boundary_source + 1
            raw_last = 15 * odd + 1
            lows.append(
                min(
                    boundary_source, raw_first // 2, 5 * odd, raw_last // 2
                ).bit_length()
            )
            highs.append(max(raw_first, raw_last).bit_length())
        beginning_width = current.bit_length()
        width = width.then(
            BlankLedger(
                target.bit_length() - beginning_width,
                min(lows) - beginning_width,
                max(highs) - beginning_width,
            )
        )
        for _ in range(copies):
            for bit, length in ((1, 1), (0, j), (1, 1)):
                if length:
                    _append_parity_run(runs, bit, length)
        tails.extend((j,) * copies)
        action_fragments.append(action)
        state = state.after_action(action, target, 2 * copies)
        account_operands(source_start, target, copies)
        current = target
        budget -= duration
        physical += duration
        normalized += ring.steps * copies

    def append_periodic_tail_bulk(ring: PeriodicTail6305Ring, groups: int) -> None:
        """Publish a certified cross-tail power without scanning its interior.

        Every physical prefix of a fixed motif is increasing in its source,
        and the sources of consecutive copies are monotone under its affine
        map. First/last motif copies thus certify *all* width extrema.
        Complete return metadata stays bounded by the existing 64-record
        publisher; the affine/carry/F5/rotation is powered as one action.
        """
        nonlocal current, budget, physical, normalized, width, state
        motif = ring.motif
        extent = len(motif) * groups
        duration = groups * ring.physical_ticks
        if (
            groups < 3
            or not ring.admits(groups)
            or ring.source != current
            or len(tails) + extent > max_returns
            or duration > budget
        ):
            raise AssertionError("changing-tail ring exceeded its exact source guard")
        preflight_additional_steps(groups * ring.steps)
        source_start = current
        word = ring.word(on_compose=account_field_composition)
        powered = word.power(groups, on_compose=account_field_composition)
        target = ring.endpoint(groups, on_power=account_power)
        if not powered.certifies(current) or powered.endpoint(current) != target:
            raise AssertionError("changing-tail power lost its parity certificate")
        first_source = current
        last_source = ring.endpoint(groups - 1, on_power=account_power)
        lower_width, upper_width = first_source.bit_length(), first_source.bit_length()
        for beginning in (first_source, last_source):
            local = beginning
            for j in motif:
                upper = 3 * ((local - 3) // 10) + 1
                if v2_positive(upper) != j:
                    raise AssertionError(
                        "changing-tail width proof lost its upper cursor"
                    )
                odd = upper >> j
                raw_first = 3 * local + 1
                first_half = raw_first >> 1
                five_odd = 5 * odd
                raw_last = 15 * odd + 1
                following = raw_last >> 1
                lower_width = min(
                    lower_width,
                    local.bit_length(),
                    first_half.bit_length(),
                    five_odd.bit_length(),
                    following.bit_length(),
                )
                upper_width = max(
                    upper_width,
                    raw_first.bit_length(),
                    raw_last.bit_length(),
                )
                if following % 10 != 3:
                    raise AssertionError("changing-tail word escaped its 3-border")
                local = following
        start_width = current.bit_length()
        width = width.then(
            BlankLedger(
                target.bit_length() - start_width,
                lower_width - start_width,
                upper_width - start_width,
            )
        )
        for _ in range(groups):
            for j in motif:
                for bit, count in ((1, 1), (0, j), (1, 1)):
                    if not count:
                        continue
                    _append_parity_run(runs, bit, count)
        tails.extend(motif * groups)
        action_fragments.append(powered)
        state = state.after_action(powered, target, 2 * extent)
        account_operands(source_start, target, groups)
        current = target
        budget -= duration
        physical += duration
        normalized += ring.steps * groups

    def periodic_tail_candidate(
        numerator: int, first_tail: int
    ) -> tuple[PeriodicTail6305Ring, int] | None:
        """Speculatively inspect at most eight border *numerators*.

        No interior digit or hypothetical full endpoint is computed before a
        three-copy modular guard succeeds. The guard is a necessary and
        sufficient future certificate for this specific repeated motif.
        """
        # The earlier fixed-tail and zero-tail rings retain their fast path.
        # Avoid extra lookahead on ordinary short source/physical horizons.
        if (
            current.bit_length() < 64
            or budget < 36
            or max_returns - len(tails) < 9
            or first_tail > 128
        ):
            return None
        observed: list[int] = []
        upper = numerator
        tick_sum = 0
        for period in range(1, 9):
            j = v2_positive(upper)
            if j > 128:
                return None
            odd = upper >> j
            if odd & 3 != 3:
                return None
            observed.append(j)
            tick_sum += j + 4
            upper = (9 * odd + 1) >> 2
            if period < 2 or len(set(observed)) == 1:
                continue
            if 3 * tick_sum > budget or 3 * period > max_returns - len(tails):
                continue
            motif = tuple(observed)
            if 3 * sum(tail + 2 for tail in motif) + 1 > 2048:
                continue
            guard, modulus = PeriodicTail6305Ring.guard_residue(motif, 3)
            if current & (modulus - 1) != guard:
                continue
            ring = PeriodicTail6305Ring.from_source(current, motif)
            groups = ring.admitted_count(ticks=budget, returns=max_returns - len(tails))
            if groups >= 3:
                return ring, groups
        return None

    # The initial 6->3, 0*->5, and 5->6->(3 or 8) are explicitly
    # source-authenticated entrance ports.  They are not guessed predecessors.
    if entry is BorderEntryPort.DIGIT_SIX:
        account_operands(current)
        append(
            0,
            1,
            current // 2,
            lower=(current // 2).bit_length(),
            upper=current.bit_length(),
        )
    elif entry is BorderEntryPort.DIGIT_ZERO:
        account_operands(current)
        if ledger is not None:
            ledger.bump(_collatz_keys.COLLATZ_PHYSICAL_BORDER_RETURN_VALUATION_CHECKS)
        exponent = v2_positive(current)
        if budget < exponent:
            record_refusal()
            return None
        account_operands(exponent, budget)
        append(
            0,
            exponent,
            current >> exponent,
            lower=(current >> exponent).bit_length(),
            upper=current.bit_length(),
        )
    if state.decimal_residue(10) == 5:
        if budget < 2:
            record_refusal()
            return None
        account_operands(current, budget)
        raw = 3 * current + 1
        append(
            1,
            1,
            raw // 2,
            lower=min(current, raw // 2).bit_length(),
            upper=raw.bit_length(),
        )

    # The lower decimal carry is fixed by the entry digit 3. Carry its exact
    # upper numerator across returns so the hot loop need not reconstruct q
    # from the complete endpoint after each selected return.
    upper_numerator: int | None = None
    first_zero_tail: int | None = None
    returns_to_three = state.decimal_residue(10) == 3
    # One exact two-sided cylinder proves a whole consecutive 3->3 band.
    # Admit and transport its radix/F5 state in a single action instead of
    # enumerating each interior return. Keep the existing variable-tail loop
    # for the first exit and all other sources.
    # Four returns need v2(x+1)>=9, equivalently x == -1 mod 512.
    # Test that one low-word predicate first; ordinary short 6305 inputs
    # never pay for a harmonic-ring object or an additional big-int valuation.
    if returns_to_three and budget >= 16 and max_returns >= 4 and current & 511 == 511:
        if ledger is not None:
            ledger.bump(_collatz_keys.COLLATZ_PHYSICAL_BORDER_RETURN_VALUATION_CHECKS)
        ring = ZeroTailFreeBorderRing.from_source(current)
        bulk = ring.admissible_count(ticks=budget, returns=max_returns)
        if bulk >= 4:
            # The demanded seam belongs to the first return only.  Match it
            # against the bulk cylinder before transporting the whole action.
            if current == source and future_carry_port is not None:
                expected_upper = 3 * ((source - 3) // 10) + 1
                if source_carry != (expected_upper, 0):
                    raise ValueError("future carry disagrees with the bulk source seam")
            preflight_additional_steps(2 * bulk)
            target = ring.endpoint(bulk, on_power=account_power)
            # `append` advances `current`; charge the operands from the
            # pre-action source while that source is still available.
            account_operands(current, target, bulk)
            append(
                1,
                2 * bulk,
                target,
                lower=current.bit_length(),
                upper=(2 * target).bit_length(),
            )
            tails.extend((0,) * bulk)
            returns += bulk
            upper_numerator = 3 * ((current - 3) // 10) + 1
            first_zero_tail = None
            if not (state.residue5 == 3 and not state.even):
                raise AssertionError(
                    "bulk three-border return ring lost F5 or returned border"
                )
    last_upper_odd: int | None = None
    while returns_to_three and len(tails) < max_returns:
        account_operands(current)
        if upper_numerator is None:
            carried_first_return = source_carry if current == source else None
            if carried_first_return is not None:
                upper_numerator, first_zero_tail = carried_first_return
            else:
                upper_numerator = 3 * ((current - 3) // 10) + 1
        account_operands(upper_numerator)
        if ledger is not None:
            ledger.bump(_collatz_keys.COLLATZ_PHYSICAL_BORDER_RETURN_VALUATION_CHECKS)
        exponent = (
            first_zero_tail
            if first_zero_tail is not None
            else v2_positive(upper_numerator)
        )
        first_zero_tail = None
        if budget < exponent + 4:
            break
        odd = upper_numerator >> exponent
        last_upper_odd = odd
        # The constant-j motif may be pumped even when j>0.  A three-copy
        # cylinder has one exact low-bit residue modulo 2**(3*(j+2)+1).
        # Reject ordinary candidates on that cheap modular guard before
        # constructing a defect, odd-prime action, or extra full endpoint.
        if (
            exponent > 0
            and budget >= 3 * (exponent + 4)
            and max_returns - len(tails) >= 3
            and 3 * (exponent + 2) + 1 <= 2048
        ):
            guard, modulus = ConstantTail6305Ring.guard_residue(exponent, 3)
            if current & (modulus - 1) == guard:
                constant_ring = ConstantTail6305Ring.from_source(current)
                copies = constant_ring.admitted_count(
                    ticks=budget, returns=max_returns - len(tails)
                )
                if copies >= 3:
                    append_constant_tail_bulk(constant_ring, copies)
                    returns += copies
                    upper_numerator = 3 * ((current - 3) // 10) + 1
                    returns_to_three = True
                    if state.residue5 != 3 or state.even:
                        raise AssertionError("constant-tail ring lost F5/2-adic exit")
                    continue
        periodic = periodic_tail_candidate(upper_numerator, exponent)
        if periodic is not None:
            periodic_ring, groups = periodic
            append_periodic_tail_bulk(periodic_ring, groups)
            returns += groups * len(periodic_ring.motif)
            upper_numerator = 3 * ((current - 3) // 10) + 1
            returns_to_three = True
            if state.residue5 != 3 or state.even:
                raise AssertionError("changing-tail power lost its F5/parity border")
            continue
        physical_before = physical
        normalized_before = normalized
        account_operands(exponent, odd, budget)
        start = current
        raw = 3 * start + 1
        account_operands(raw)
        # One odd step takes two physical ticks.  The exact zero tail is
        # determined by v2(3*q+1), including exponent zero.
        append(
            1,
            1,
            raw // 2,
            lower=min(start, raw // 2).bit_length(),
            upper=raw.bit_length(),
        )
        if exponent:
            target = 5 * odd
            append(
                0,
                exponent,
                target,
                lower=target.bit_length(),
                upper=current.bit_length(),
            )
        if current != 5 * odd:
            raise AssertionError("border zero tail lost its upper odd coordinate")
        raw = 15 * odd + 1
        append(
            1,
            1,
            raw // 2,
            lower=min(current, raw // 2).bit_length(),
            upper=raw.bit_length(),
        )
        if (
            physical - physical_before != exponent + 4
            or normalized - normalized_before != exponent + 2
        ):
            raise AssertionError("border return lost its distinct clocks")
        tails.append(exponent)
        upper_numerator = next_6305_upper_numerator(odd)
        returns_to_three = upper_numerator is not None
        # The independently transported F5 and parity ports check the exact
        # output of the upper carry cylinder before another return is admitted.
        if state.residue5 != 3 or (not state.even) != returns_to_three:
            raise AssertionError("upper/lower carry ports disagree with F5 and parity")
        if returns_to_three:
            returns += 1
        else:
            break

    if not tails:
        record_refusal()
        return None

    if returns_to_three:
        exit_port = (
            BorderExitPort.RETURN_TO_THREE
            if budget
            else BorderExitPort.RETURN_AT_HORIZON
        )
    else:
        if last_upper_odd is None:
            raise AssertionError("8 exit lacks the upper odd carry coordinate")
        endpoint_residue20 = ((15 * (last_upper_odd & 7) + 1) >> 1) % 20
        if endpoint_residue20 == 8:
            exit_port = BorderExitPort.EIGHT_TO_FOUR
        elif endpoint_residue20 == 18:
            exit_port = BorderExitPort.EIGHT_TO_NINE
        else:
            raise AssertionError("8 border has an impossible upper carry residue")
        if state.residue5 != 3 or state.even is False:
            raise AssertionError("8 border disagrees with transported F5/parity ports")
        if state.decimal_residue(10) != 8:
            raise AssertionError("upper carry exit did not reach an 8 digit")
        if budget:
            # Project the complete 8->9 suffix before mutating the local run
            # program.  In particular, a rejected candidate never allocates
            # the potentially large `3**run` endpoint and never preflights the
            # dyadic coefficient payload it will not publish.
            projected_physical = physical + 1
            projected_budget = budget - 1
            projected_run = 0
            projected_guard_valuation = 0
            if exit_port is BorderExitPort.EIGHT_TO_NINE:
                projected_current = current // 2
                projected_guard = projected_current + 1
                account_operands(projected_current, projected_guard, projected_budget)
                if ledger is not None:
                    ledger.bump(
                        _collatz_keys.COLLATZ_PHYSICAL_BORDER_RETURN_VALUATION_CHECKS
                    )
                projected_guard_valuation = v2_positive(projected_guard)
                projected_run = min(projected_guard_valuation, projected_budget // 2)
                projected_physical += 2 * projected_run
            if below_minimum(projected_physical):
                return None
            final_threshold_admitted = True
            account_operands(current, budget)
            append(
                0,
                1,
                current // 2,
                lower=(current // 2).bit_length(),
                upper=current.bit_length(),
            )
            if exit_port is BorderExitPort.EIGHT_TO_NINE:
                # A newly produced interior 9 always has the authenticated
                # incoming 8.  Pump the odd 9->8 return where the budget
                # contains complete normalized odd steps.
                guard_valuation = projected_guard_valuation
                run = projected_run
                if run:
                    # Reserve before constructing the potentially large
                    # powered endpoint, not after `3**run` has allocated it.
                    if preflight is not None:
                        preflight(sum(length for _, length in runs) + run)
                    before = current
                    account_operands(before, run)
                    endpoint = (3**run) * ((before + 1) >> run) - 1
                    account_operands(endpoint)
                    append(
                        1,
                        run,
                        endpoint,
                        lower=before.bit_length(),
                        upper=(2 * endpoint).bit_length(),
                    )
                    exit_port = (
                        BorderExitPort.EIGHT_TO_NINE_TO_EIGHT
                        if run == guard_valuation
                        else BorderExitPort.EIGHT_TO_NINE_OPEN
                    )
                else:
                    exit_port = BorderExitPort.EIGHT_TO_NINE_PENDING

    if not runs:
        return None
    if not final_threshold_admitted and below_minimum(physical):
        return None
    # The resource owner authorizes every coefficient allocation before the
    # powered field action is constructed, not after its large limbs exist.
    if preflight is not None:
        preflight(sum(count for _, count in runs))
    fields = DyadicTerminalFieldAction.identity()
    for fragment in action_fragments:
        if isinstance(fragment, DyadicTerminalFieldAction):
            segment = fragment
        else:
            bit, count = fragment
            segment = (
                DyadicTerminalFieldAction.one_run(count)
                if bit
                else DyadicTerminalFieldAction.zero_run(count)
            )
            account_operands(*segment.coefficient_snapshot())
        fields = compose_fields(fields, segment)
    odd_count = sum(length for bit, length in runs if bit)
    if (
        fields.steps != normalized
        or fields.steps + odd_count != physical
        or fields.endpoint(source) != current
    ):
        raise AssertionError("border-return composed action differs from its exit")
    binding: tuple[object, ...] = (
        border_return_path(entry.value, state.decimal_residue(10)),
        source,
        current,
        physical,
        odd_count,
        fields,
        width,
        tuple(runs),
        tuple(tails),
        returns,
        entry,
        exit_port,
    )
    macro = object.__new__(BorderReturnMacro)
    for name, value in zip(
        (
            "identity",
            "source",
            "endpoint",
            "physical_ticks",
            "odd_symbols",
            "fields",
            "width_blank",
            "parts",
            "zero_tails",
            "returns",
            "entry_port",
            "exit_port",
        ),
        binding,
        strict=True,
    ):
        object.__setattr__(macro, name, value)
    object.__setattr__(macro, "_binding", binding)
    object.__setattr__(macro, "_issuer", _ISSUER)
    validate_border_return_macro(macro)
    return macro


__all__ = [
    "BorderReturnMacro",
    "select_border_return_macro",
    "validate_border_return_macro",
]
