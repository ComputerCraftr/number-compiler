"""Bounded finite exclusion of positive centered Mahler seeds."""

from __future__ import annotations

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.antihydra.mahler_joint_future import (
    MahlerJointFutureAction,
)
from number_compiler.sequences.antihydra.mahler_split_window import (
    bounded_word_capacity,
)


def pure_exclusion(
    bits: int,
    depth: int,
    exit_limit: int,
    *,
    max_work: int,
    ledger: ResourceLedger,
) -> dict[str, int]:
    """Find first empty finite guards for positive seeds admitted at depth.

    Every setup branch, range inspection and continuation step is charged.
    The upper endpoint 2**bits is outside this positive half-open range.
    """
    require_integer(bits, "seed bits", 1, 56)
    require_integer(depth, "admission depth", bits, 90)
    require_integer(exit_limit, "exit limit", depth, 190)
    require_integer(max_work, "maximum work", 0, 1_000_000)
    if type(ledger) is not ResourceLedger:
        raise TypeError("finite exclusion requires a resource ledger")
    if not max_work:
        raise BlockContextBudgetExceeded("finite exclusion exceeds work budget")
    split = min(bits, depth // 2)
    capacity, setup = bounded_word_capacity(depth, split, max_work)
    owner = ledger.register("mahler-finite-exclusion", "observer-scratch")
    # Include both source fronts, sorted entries, and result references.
    # Each positive survivor must be inspected through at least depth.
    slots = min(1 << bits, (max_work - setup) // depth + 1)
    reserve = 128 + capacity * (90 + depth // 4) + 12 * slots
    with ledger.reservation(owner, nodes=reserve):
        index = MahlerJointFutureAction.split_window_index(
            depth, split, max_words=capacity
        )
        if index.setup_branches != setup:
            raise ArithmeticError("finite exclusion source setup disagrees")
        seeds = index.seeds(bits, max_candidates=slots, max_nodes=max_work - setup)
        scanned = index.last_nodes
        candidates = index.last_candidates
        work = setup + scanned
        first_exit = 0
        last_exit = 0
        last_seed = 0
        unresolved = 0
        continuation_steps = 0
        for seed in seeds:
            current, upper = seed, 1
            for tick in range(1, exit_limit + 1):
                if work >= max_work:
                    raise BlockContextBudgetExceeded(
                        "finite exclusion exceeds work budget"
                    )
                work += 1
                continuation_steps += 1
                upper = min(1 << tick, 3 * upper - (1 << tick) * (current & 1))
                current = (3 * current + 1) // 2
                if upper <= 0:
                    if tick <= depth:
                        raise ArithmeticError("source window admitted an empty guard")
                    if not first_exit or tick < first_exit:
                        first_exit = tick
                    if tick > last_exit:
                        last_exit, last_seed = tick, seed
                    break
            else:
                unresolved += 1
        return {
            "positive_count": len(seeds),
            "first_exit": first_exit,
            "last_exit": last_exit,
            "last_seed": last_seed,
            "unresolved": unresolved,
            "work_units": work,
            "setup_branches": setup,
            "range_nodes": scanned,
            "candidate_tests": candidates,
            "continuation_steps": continuation_steps,
        }


def finite_exclusion(
    bits: int, depth: int, exit_limit: int, *, max_work: int, ledger: ResourceLedger
) -> dict[str, int]:
    """Check finite continuation only for the strict positive admission window."""
    from number_compiler.arithmetic.contracts.input_validation import (
        is_exact_integer_tuple,
    )
    from number_compiler.kernels import native_continuant_module

    require_integer(bits, "seed bits", 1, 56)
    require_integer(depth, "depth", bits, 90)
    require_integer(exit_limit, "exit limit", depth, 190)
    require_integer(max_work, "maximum work", 1, 1_000_000)
    split = depth // 2
    native = (
        getattr(native_continuant_module(), "mahler_range", None)
        if 1 <= split <= bits
        else None
    )
    if native is None:
        return pure_exclusion(bits, depth, exit_limit, max_work=max_work, ledger=ledger)
    capacity, _ = bounded_word_capacity(depth, split, max_work)
    owner = ledger.register("mahler-packed-window", "observer-scratch")
    with ledger.reservation(owner, nodes=capacity + 4096 + 256):
        packet = native(bits, depth, exit_limit, max_work, capacity)
        if not is_exact_integer_tuple(packet) or len(packet) != 13 or min(packet) < 0:
            raise ArithmeticError("invalid packed window receipt")
        count, raw, left, right, first, last, seed, unresolved, work = packet[:9]
        setup, probes, jumps, scalar = packet[9:]
        ticks = 8 * jumps + scalar
        if (
            right != capacity
            or not left
            or count >= raw
            or count >= 1 << bits
            or unresolved > count
            or setup not in (0, 2048)
            or bool(setup) != bool(probes)
            or not jumps <= probes <= jumps + count
            or not count * (depth - split) <= ticks <= count * (exit_limit - split)
            or not raw + setup + probes + scalar <= work <= max_work
            or (
                not (depth < first <= last <= exit_limit and 0 < seed < 1 << bits)
                if count > unresolved
                else any((first, last, seed))
            )
        ):
            raise ArithmeticError("inconsistent packed exclusion receipt")
        return dict(
            positive_count=count,
            raw_hits=raw,
            left_words=left,
            right_words=right,
            packed_bytes=8 * right,
            atlas_setup=setup,
            atlas_probes=probes,
            atlas_jumps=jumps,
            scalar_steps=scalar,
            first_exit=first,
            last_exit=last,
            last_seed=seed,
            unresolved=unresolved,
            work_units=work,
        )
