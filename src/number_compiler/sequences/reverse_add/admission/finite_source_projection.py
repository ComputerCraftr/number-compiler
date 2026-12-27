"""A bounded third digit from already-issued source carry summaries."""

from number_compiler.arithmetic.carry.carry_monoid import (
    CarryFn,
    apply_carry_fn,
    compose_carry_fn,
)
from number_compiler.arithmetic.carry.finite_pair_transfer import (
    UnresolvedPairWindow,
    finite_pair_digit,
    finite_pair_layer,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.cylinder_chart import right_dyadic_blocks
from number_compiler.arithmetic.contracts.scoped_handles import ExactSource
from number_compiler.resources.metric_keys import reverse_add as keys
from number_compiler.sequences.reverse_add.carry_boundary.source_ports import (
    SourceCarryPorts,
)


def issued_prefix_carry(ports: SourceCarryPorts, layer: int, extent: int) -> int | None:
    """Read only exact retained blocks; never discover or publish a summary."""
    cache = ports.audit_snapshot().cache.container
    effect = CarryFn.ID
    for start, span in right_dyadic_blocks(0, extent):
        action = cache.get((layer, start, span))
        if action is None:
            return None
        if type(action) is not CarryFn:
            raise ValueError("source carry interval cache was altered")
        effect = compose_carry_fn(effect, action)
        if effect is not CarryFn.ID:
            break
    return apply_carry_fn(effect, 0)


def issued_third_digit(
    ports: SourceCarryPorts, source: ExactSource, position: int
) -> int | None:
    """Use two previously issued birth summaries and one finite source aperture.

    The returned digit is only for this source and position.  A missing birth,
    unresolved rail or insufficient scratch falls back to the original owner.
    """
    if type(ports) is not SourceCarryPorts or type(source) is not ExactSource:
        raise TypeError("finite source projection requires an issued source owner")
    ports.check_source(source)
    width = ports.width
    base = source.base
    if base not in (2, 3, 4, 10) or type(position) is not int:
        return None
    if position < 4 or position + 5 > width // 2:
        return None
    first = issued_prefix_carry(ports, 1, width)
    if first is None:
        return None
    second = issued_prefix_carry(ports, 2, width + first)
    if second is None:
        return None
    work_unit = 8 * (2 * base - 1) ** 2
    owner = ports.audit_snapshot().workspace_owner
    try:
        ports.ledger.reserve(owner, nodes=72, entries=72)
    except BlockContextBudgetExceeded:
        return None
    try:
        ports.ledger.bump(keys.REVERSE_SOURCE_FINITE_THIRD_DIGIT_WORK, work_unit * 21)
        cells = [1 << ports.first_pair(i) for i in range(position - 4, position + 5)]
        try:
            for step, birth in enumerate((first, second)):
                cells, _ = finite_pair_layer(
                    cells,
                    base,
                    birth,
                    4 - step,
                    5 - step,
                    ordered=False,
                    max_work=work_unit * len(cells),
                )
            digit = finite_pair_digit(cells, base, 2, max_work=work_unit * len(cells))
        except UnresolvedPairWindow:
            return None
    finally:
        ports.ledger.release(owner, nodes=72, entries=72)
    ports.check_source(source)
    ports.ledger.bump(keys.REVERSE_SOURCE_FINITE_THIRD_DIGIT_DEMANDS)
    return digit
