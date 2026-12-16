"""Bounded first passage to one on the physical Collatz clock."""

from __future__ import annotations

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.two_adic import v2_positive
from number_compiler.hashlife.execution.dyadic_return_runs import RunArithmeticWorkspace
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import collatz as _policy_keys
from number_compiler.sequences.collatz.admission.unified_skew_admission import (
    admit_next_unified_segment,
)
from number_compiler.sequences.collatz.carry_boundary.boundary_templates import (
    BoundaryActionTemplateMemo,
)
from number_compiler.sequences.collatz.carry_boundary.terminal_preimage import (
    probe_terminal_power2_macro,
)


def first_collatz_one(
    seed: int,
    *,
    max_steps: int,
    max_state_bits: int,
    ledger: ResourceLedger | None = None,
) -> int:
    """Return the first physical tick reaching one, or refuse outside the budget.

    The arithmetic state, physical clock and bounded action workspace are the
    only retained state. A segment ending above four cannot have visited one,
    because subsequent physical states would lie in the cycle 1, 4, 2.
    """
    current = require_integer(seed, "Collatz seed", 1)
    limit = require_integer(max_steps, "--max-steps", 0)
    width_limit = require_integer(max_state_bits, "--max-state-bits", 1)
    if current.bit_length() > width_limit:
        raise BudgetExhausted("Collatz source exceeds --max-state-bits")
    if ledger is None:
        ledger = ResourceLedger(10_000, 20_000)
    elif (
        ledger.max_nodes is None
        or ledger.max_nodes > 10_000
        or ledger.max_cache_entries is None
        or ledger.max_cache_entries > 20_000
    ):
        raise BudgetExhausted("Collatz first-hit ledger exceeds its resource limits")
    if current == 1:
        ledger.bump(_policy_keys.COLLATZ_FIRST_HIT_PHYSICAL_TICKS, 0)
        return 0
    scratch = RunArithmeticWorkspace.for_ledger(ledger, "collatz_first_hit")
    ticks = 0
    first_odd_source = True
    with scratch.scope(), BoundaryActionTemplateMemo(ledger) as templates:
        while current != 1:
            remaining = limit - ticks
            if remaining <= 0:
                raise BudgetExhausted("Collatz first hit exceeds --max-steps")
            scratch.require_bits(
                16 * (current.bit_length() + remaining.bit_length() + 8)
            )
            if current & 1:
                terminal = probe_terminal_power2_macro(
                    current,
                    remaining,
                    ledger=ledger,
                    scratch=scratch,
                    control_bits=max(1, remaining.bit_length()),
                )
                if terminal is not None:
                    if (
                        current.bit_length() + terminal.width_blank.maximum
                        > width_limit
                    ):
                        raise BudgetExhausted("Collatz state exceeds --max-state-bits")
                    ledger.bump(_policy_keys.COLLATZ_FIRST_HIT_TERMINAL_ACTIONS)
                    ledger.bump(
                        _policy_keys.COLLATZ_FIRST_HIT_PHYSICAL_TICKS,
                        terminal.physical_ticks,
                    )
                    return ticks + terminal.physical_ticks
            else:
                divisions = min(v2_positive(current), remaining)
                current >>= divisions
                ticks += divisions
                ledger.bump(_policy_keys.COLLATZ_FIRST_HIT_HALVING_ACTIONS)
                ledger.bump(_policy_keys.COLLATZ_FIRST_HIT_PHYSICAL_TICKS, divisions)
                continue

            # A certified halving prefix reaches the same odd source as a
            # direct query. The local mixed clock starts at that source.
            # Endpoint > 4 excludes any earlier visit to the 1,4,2 cycle.
            try_mixed = first_odd_source and current.bit_length() >= 128
            first_odd_source = False
            if try_mixed and remaining >= 64:
                from number_compiler.sequences.collatz.carry_boundary.mixed_clock_macros import (
                    select_mixed_clock_macro,
                    validate_mixed_clock_macro,
                )

                try:
                    mixed = select_mixed_clock_macro(
                        current,
                        remaining,
                        templates=templates,
                        max_preview_bits=32,
                        minimum_preview_repeat=8,
                    )
                except BlockContextBudgetExceeded:
                    mixed = None
                if mixed is not None:
                    validate_mixed_clock_macro(mixed)
                    width = mixed.width_blank
                    if (
                        mixed.source == current
                        and mixed.fields.certifies(current)
                        and mixed.physical_ticks <= remaining
                        and mixed.endpoint > 4
                        and width is not None
                        and current.bit_length() + width.maximum <= width_limit
                    ):
                        current = mixed.endpoint
                        ticks += mixed.physical_ticks
                        ledger.bump(_policy_keys.COLLATZ_FIRST_HIT_SEGMENT_ACTIONS)
                        ledger.bump(
                            _policy_keys.COLLATZ_FIRST_HIT_PHYSICAL_TICKS,
                            mixed.physical_ticks,
                        )
                        continue

            def preflight(steps: int, source_width: int = current.bit_length()) -> None:
                scratch.require_bits(16 * (source_width + steps + 8))

            admitted = admit_next_unified_segment(
                current, remaining, templates, preflight, ledger=ledger
            )
            if admitted is not None:
                _identity, odds, action, width, _factors, _witness = admitted
                elapsed = action.steps + odds
                if not 0 < elapsed <= remaining or not action.certifies(current):
                    raise ValueError("Collatz segment failed source or clock admission")
                endpoint = action.endpoint(current)
                if endpoint > 4 and current.bit_length() + width.maximum <= width_limit:
                    current = endpoint
                    ticks += elapsed
                    ledger.bump(_policy_keys.COLLATZ_FIRST_HIT_SEGMENT_ACTIONS)
                    ledger.bump(_policy_keys.COLLATZ_FIRST_HIT_PHYSICAL_TICKS, elapsed)
                    continue

            # One physical odd step is exact and cannot visit one for current > 1.
            raw = 3 * current + 1
            if raw.bit_length() > width_limit:
                raise BudgetExhausted("Collatz state exceeds --max-state-bits")
            current = raw
            ticks += 1
            ledger.bump(_policy_keys.COLLATZ_FIRST_HIT_ODD_ACTIONS)
            ledger.bump(_policy_keys.COLLATZ_FIRST_HIT_PHYSICAL_TICKS)
    return ticks
