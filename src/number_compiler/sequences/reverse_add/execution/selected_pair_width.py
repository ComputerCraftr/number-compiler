"""Selected physical width changes from an authenticated reverse/add source."""

from __future__ import annotations

from number_compiler.arithmetic.automata.hasse_phase import (
    LucasPhaseDemand,
    SelectedWidth,
    WidthChannel,
)
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.reverse_add.admission.source_workspace import (
    ReverseSourceImageWorkspace,
)


def _only_first_two(demand: LucasPhaseDemand) -> bool:
    if demand.horizon <= 2:
        return True
    possible_bits = (1 << (demand.horizon - 1).bit_length()) - 1
    high_bits = possible_bits & ~1
    return demand.forbidden & high_bits == high_bits


def selected_pair_width_from_source(
    workspace: ReverseSourceImageWorkspace,
    demand: LucasPhaseDemand,
    channel: WidthChannel,
    *,
    max_steps: int,
) -> SelectedWidth:
    """Select at most two physical width changes from the source carry ports.

    The first and second carry terminals bind their respective widths, including
    the first growth's reflected-coordinate shift. No successor row is issued.
    """
    if type(workspace) is not ReverseSourceImageWorkspace:
        raise TypeError("selected width requires a reverse/add source workspace")
    if type(demand) is not LucasPhaseDemand or type(channel) is not WidthChannel:
        raise TypeError("selected width requires a Lucas demand and width channel")
    max_steps = require_integer(max_steps, "source step budget", 0)
    workspace.check_open()
    if workspace.base != 10:
        raise ValueError("selected width demand requires a decimal source")
    if demand.empty or channel is WidthChannel.SHRINK:
        return SelectedWidth(0, 0)
    if not _only_first_two(demand):
        return SelectedWidth(
            None, 0, reason="Q19 temporal source closure beyond two steps is not issued"
        )
    selected_first, selected_second = demand.contains(0), demand.contains(1)
    required = 2 if selected_second else 1 if selected_first else 0
    if workspace.steps < required:
        raise ValueError("selected width exceeds its source action")
    if required > max_steps:
        return SelectedWidth(
            None, 0, reason="source width action exceeds its step budget"
        )
    if not required:
        return SelectedWidth(0, 0)
    ports = workspace.boundary_source_ports()
    width = ports.width
    first = ports.terminal
    result = first if selected_first else 0
    if selected_second:
        second = ports.second_width() - width - first
        if second not in (0, 1):
            raise ValueError("second physical width has an invalid birth")
        result += second
    workspace.check_open()
    return SelectedWidth(result % 9, required)


def selected_pair_width(
    seed: int,
    demand: LucasPhaseDemand,
    channel: WidthChannel,
    *,
    max_steps: int,
    max_state_bits: int,
) -> SelectedWidth:
    """Create one bounded source for the exact selected width request."""
    seed = require_integer(seed, "reverse/add seed", 0)
    max_state_bits = require_integer(max_state_bits, "source bit budget", 1)
    if type(demand) is not LucasPhaseDemand or type(channel) is not WidthChannel:
        raise TypeError("selected width requires a Lucas demand and width channel")
    if seed.bit_length() > max_state_bits:
        return SelectedWidth(
            None, 0, reason="reverse/add source exceeds its bit budget"
        )
    # Refuse before constructing the source when the physical recurrence has
    # no authenticated successor action for this request.
    max_steps = require_integer(max_steps, "source step budget", 0)
    if demand.empty or channel is WidthChannel.SHRINK:
        return SelectedWidth(0, 0)
    if not _only_first_two(demand):
        return SelectedWidth(
            None, 0, reason="Q19 temporal source closure beyond two steps is not issued"
        )
    ledger = ResourceLedger()
    workspace = ReverseSourceImageWorkspace(
        ledger, seed, min(demand.horizon, 2), base=10
    )
    try:
        return selected_pair_width_from_source(
            workspace, demand, channel, max_steps=max_steps
        )
    finally:
        workspace.dispose()
