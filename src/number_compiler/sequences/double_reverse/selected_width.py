"""Selected physical width actions from the authenticated 2rev10 source."""

from __future__ import annotations

from number_compiler.arithmetic.automata.hasse_phase import (
    LucasPhaseDemand,
    SelectedWidth,
    WidthChannel,
)
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.sequences.double_reverse.temporal_hashlife_borders import (
    PHYSICAL_GROWTH_CYCLES,
)
from number_compiler.sequences.double_reverse.temporal_mixed_adic_consumer import (
    source_entry_word,
)


def selected_c0_width(
    seed: int,
    demand: LucasPhaseDemand,
    channel: WidthChannel,
    *,
    max_steps: int,
    max_state_bits: int,
) -> SelectedWidth:
    """Contract selected physical changes after one bounded source admission.

    The C0 edge remains the physical admission authority. Its checked successor
    relation fixes both the next phase and width response for either inward
    carry. The four phase masses are query observations, not action keys.
    """
    seed = require_integer(seed, "2rev10 seed", 0)
    max_steps = require_integer(max_steps, "2rev10 admission steps", 0)
    max_state_bits = require_integer(max_state_bits, "2rev10 admission bits", 1)
    if type(demand) is not LucasPhaseDemand or type(channel) is not WidthChannel:
        raise TypeError("selected width needs its typed source demand")
    if seed.bit_length() > min(4096, max_state_bits):
        return SelectedWidth(None, 0, reason="source admission width budget exceeded")
    if demand.empty or seed == 0:
        return SelectedWidth(0, 0)

    prefix = observed = attempted = admission_digits = 0

    def accept(index: int, delta: int) -> None:
        nonlocal prefix, observed
        observed = index + 1
        if demand.contains(index):
            prefix = (prefix + channel.select(delta)) % 9

    def charge_source(count: int) -> None:
        nonlocal attempted, admission_digits
        attempted += 1
        admission_digits += count

    limit = min(64, max_steps, demand.horizon)
    issued = source_entry_word(
        seed,
        limit,
        max_state_bits=min(4096, max_state_bits),
        on_width_delta=accept,
        on_source_read=charge_source,
    )
    if issued is None:
        if observed == demand.horizon:
            return SelectedWidth(
                prefix, observed, physical_admission_digits=admission_digits
            )
        return SelectedWidth(
            None,
            attempted,
            reason="physical C0 source not admitted",
            physical_admission_digits=admission_digits,
        )
    entry, _digits, work = issued
    if work != admission_digits:
        raise AssertionError("source admission work disagrees with width events")
    whole = demand.masses(4, modulus=9)
    prior = LucasPhaseDemand(
        entry.generation, demand.required, demand.forbidden
    ).masses(4, modulus=9)
    growth = PHYSICAL_GROWTH_CYCLES[entry.phase]
    if channel is WidthChannel.SHRINK:
        contribution = 0
    else:
        contribution = sum(
            (whole[phase] - prior[phase]) * growth[(phase - entry.generation) % 4]
            for phase in range(4)
        )
    return SelectedWidth(
        (prefix + contribution) % 9,
        entry.generation,
        physical_admission_digits=admission_digits,
    )
