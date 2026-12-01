"""Selected physical width changes from an authenticated reverse/add source."""

from __future__ import annotations

from number_compiler.arithmetic.automata.hasse_phase import (
    LucasPhaseDemand,
    SelectedWidth,
    WidthChannel,
)
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import reverse_add as keys
from number_compiler.sequences.reverse_add.admission.source_workspace import (
    ReverseSourceImageWorkspace,
)


def _only_prefix(demand: LucasPhaseDemand, extent: int) -> bool:
    """Test all selected ticks are in the checked physical prefix."""
    if demand.horizon <= extent:
        return True
    selected = sum(demand.contains(tick) for tick in range(extent))
    return demand.masses(1, cap=extent + 1)[0] == selected


def _uv_selected_width(
    workspace: ReverseSourceImageWorkspace, demand: LucasPhaseDemand
) -> SelectedWidth:
    """Read the nine checked births only after the source's U/V DFA accepts."""
    from number_compiler.sequences.reverse_add.execution.q19_uv_gram import (
        source_uv_guard,
    )

    source = workspace.actions.source(workspace.source)
    owner = workspace.adapter.q19_output_owner(source)
    workspace.register_source_payload_audit_contract()
    before = workspace.ledger.counters.get(keys.REVERSE_Q19_UV_GUARD_NODES, 0)
    with source_uv_guard(owner, owner.initial) as admitted:
        nodes = (
            workspace.ledger.counters.get(keys.REVERSE_Q19_UV_GUARD_NODES, 0) - before
        )
        if admitted is None:
            return SelectedWidth(
                None,
                0,
                reason="Q19 U/V source guard did not accept",
                source_guard_nodes=nodes,
            )
        # uv_actual_three_steps and uv_protected_steps certify the physical
        # birth choices while binding the ordered reflected carries at each seam.
        selected = sum(demand.contains(tick) for tick in (0, 2, 4, 6, 8)) % 9
        workspace.check_open()
        workspace.ledger.bump(keys.REVERSE_Q19_UV_SELECTED_WIDTH_ADMISSIONS)
        return SelectedWidth(selected, 0, source_guard_nodes=nodes)


def selected_pair_width_from_source(
    workspace: ReverseSourceImageWorkspace,
    demand: LucasPhaseDemand,
    channel: WidthChannel,
    *,
    max_steps: int,
) -> SelectedWidth:
    """Select physical width changes from the carry ports or checked U/V source.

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
    if not _only_prefix(demand, 2):
        if not _only_prefix(demand, 9):
            return SelectedWidth(
                None, 0, reason="selected Q19 source closure is not issued"
            )
        if workspace.steps < 9 and not _only_prefix(demand, workspace.steps):
            raise ValueError("selected width exceeds its source action")
        if max_steps < 9 and not _only_prefix(demand, max_steps):
            return SelectedWidth(
                None, 0, reason="source width action exceeds its step budget"
            )
        return _uv_selected_width(workspace, demand)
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
    return SelectedWidth(result % 9, 0, source_port_layers=required)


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
    if not _only_prefix(demand, 9):
        return SelectedWidth(
            None, 0, reason="selected Q19 source closure is not issued"
        )
    ledger = ResourceLedger()
    workspace = ReverseSourceImageWorkspace(
        ledger, seed, min(demand.horizon, 9), base=10
    )
    try:
        return selected_pair_width_from_source(
            workspace, demand, channel, max_steps=max_steps
        )
    finally:
        workspace.dispose()
