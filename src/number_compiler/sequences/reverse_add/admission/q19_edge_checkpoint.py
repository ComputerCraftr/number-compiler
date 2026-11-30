"""Bounded two-ended physical source receipts for the reverse/add edge observer."""

from __future__ import annotations

import os
from collections.abc import Callable, Generator
from contextlib import ExitStack, contextmanager, nullcontext
from typing import TYPE_CHECKING, Final, NamedTuple

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import is_exact_object_tuple
from number_compiler.kernels import (
    checked_decimal_edges,
    decimal_edge_kernel,
    decimal_edge_platform_supported,
)
from number_compiler.resources.metric_keys import reverse_add as keys
from number_compiler.resources.process_cache import MISSING, get_process_cache

if TYPE_CHECKING:
    from number_compiler.sequences.reverse_add.carry_boundary.boundary_window import (
        ReverseBoundaryWindowObservation,
        ReverseBoundaryWindowObserver,
    )

_EDGE_DEPTH = 256
_ISSUER = object()
_KIND: Final[str] = "q19-two-ended-source-v1"
_START = ("frontier",)


class EdgeReceipt(NamedTuple):
    age: int
    high: bytes
    low: bytes
    width: int
    work: int


class EdgeReadout(NamedTuple):
    high: bytes
    low: bytes
    width: int
    work: int
    reused: int


def _receipt(value: object, source_width: int) -> EdgeReceipt:
    if not is_exact_object_tuple(value) or len(value) != 5:
        raise ValueError("malformed Q19 edge receipt")
    age, high, low, width, work = value
    if (
        type(age) is not int
        or age < 1
        or type(high) is not bytes
        or type(low) is not bytes
        or len(high) != len(low)
        or not 2 <= len(high) <= _EDGE_DEPTH
        or any(digit > 9 for digit in high + low)
        or high[0] == 0
        or type(width) is not int
        or not max(source_width, 2 * len(high)) <= width <= source_width + age
        or type(work) is not int
        or work < 0
    ):
        raise ValueError("invalid Q19 edge receipt")
    return EdgeReceipt(age, high, low, width, work)


@contextmanager
def source_edges(
    observer: ReverseBoundaryWindowObserver, digits: tuple[int, ...]
) -> Generator[tuple[EdgeReadout | None, int], None, None]:
    """Read exact endpoint edges and optionally retain one source-qualified prefix."""
    steps = observer.generation
    width = len(digits)
    workspace = observer.source_workspace
    if (
        os.environ.get("NUMBER_COMPILER_ENABLE_Q19_EDGE_CHECKPOINT") != "1"
        or not decimal_edge_platform_supported()
        or workspace is None
        or not 32 <= steps <= 96
        or width < 2 * _EDGE_DEPTH
        or observer.max_states < _EDGE_DEPTH
        or (2 * _EDGE_DEPTH + 1) * steps > observer.max_compositions
    ):
        yield None, 0
        return
    kernel = decimal_edge_kernel()
    if kernel is None:
        yield None, 0
        return
    workspace.check_request(observer.seed, steps, 10)
    original = workspace.actions.source(workspace.source)
    if original.digits is not digits or original.base != 10:
        raise ValueError("Q19 edge source no longer matches its owner")
    shared = workspace.adapter.shared_cache
    with ExitStack() as stack:
        try:
            stack.enter_context(
                observer.ledger.reservation(
                    observer.relations.workspace_owner,
                    entries=8,
                    nodes=8 * _EDGE_DEPTH + 32,
                )
            )
        except BlockContextBudgetExceeded:
            yield None, 0
            return
        try:
            lease = stack.enter_context(
                get_process_cache().acquire("reverse-add", _KIND, (10, observer.seed))
                if shared
                else nullcontext(None)
            )
        except BlockContextBudgetExceeded:
            yield None, 0
            return
        prior = MISSING if lease is None else lease.get_issued(_START, _ISSUER)
        age = spent = 0
        old = None
        if prior is not MISSING:
            candidate = _receipt(prior, width)
            if candidate.age <= steps and candidate.work <= observer.max_compositions:
                old = candidate
        if old is None:
            high = bytes(reversed(digits[-_EDGE_DEPTH:]))
            low = bytes(digits[:_EDGE_DEPTH])
            current_width = width
            observer.ledger.bump(keys.REVERSE_Q19_EDGE_SOURCE_READS, 2 * _EDGE_DEPTH)
        else:
            age, high, low, current_width, spent = old
        if age == steps:
            observer.ledger.bump(keys.REVERSE_Q19_EDGE_REUSED_TICKS, age)
            yield EdgeReadout(high, low, current_width, 0, age), 0
            return
        observer.ledger.bump(keys.REVERSE_Q19_EDGE_NATIVE_CALLS)
        response = kernel(high, low, current_width, steps - age, 1, width + steps)
        result = checked_decimal_edges(
            response,
            extent=len(high),
            width_limit=width + steps,
            cell_limit=(2 * len(high) + 1) * (steps - age),
        )
        work = response[3]
        observer.ledger.bump(keys.REVERSE_Q19_EDGE_CELLS, work)
        if result is None:
            yield None, work
            return
        high_out, low_out, width_out = result
        receipt = _receipt((steps, high_out, low_out, width_out, spent + work), width)
        workspace.check_request(observer.seed, steps, 10)
        if receipt.work > observer.max_compositions:
            raise ValueError("Q19 edge receipt exceeded its work budget")
        observer.ledger.bump(keys.REVERSE_Q19_EDGE_REUSED_TICKS, age)
        yield EdgeReadout(high_out, low_out, width_out, work, age), work
        if lease is not None:

            def preserve(_key: tuple[object, ...], old: object, new: object) -> bool:
                previous, candidate = _receipt(old, width), _receipt(new, width)
                if previous.age == candidate.age and previous != candidate:
                    raise ValueError("conflicting Q19 edge receipts")
                return previous.age >= candidate.age

            lease.put_issued_batch({_START: tuple(receipt)}, _ISSUER, keep=preserve)


def publish_source_edges(
    observer: ReverseBoundaryWindowObserver,
    digits: tuple[int, ...],
    publish: Callable[[ReverseBoundaryWindowObservation], None],
    rollback: Callable[[], None],
) -> tuple[ReverseBoundaryWindowObservation | None, int]:
    """Publish the edge result before committing its source-owned receipt."""
    from number_compiler.sequences.reverse_add.carry_boundary.boundary_window import (
        ReverseBoundaryWindowObservation,
    )

    published = False
    try:
        with source_edges(observer, digits) as (edge, work):
            if edge is None:
                return None, work
            observer.ledger.bump(keys.REVERSE_BOUNDARY_WINDOW_QUERIES)
            result = ReverseBoundaryWindowObservation(
                "available",
                observer.seed,
                observer.generation,
                edge.width,
                "".join(str(digit) for digit in edge.high[:2]),
                "".join(str(digit) for digit in reversed(edge.low[:2])),
                2,
                1,
                0,
                0,
                0,
                None,
            )
            publish(result)
            published = True
            return result, work
    except BaseException:
        if published:
            rollback()
        raise
