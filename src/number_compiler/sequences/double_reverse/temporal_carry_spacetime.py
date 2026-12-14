"""Finite exact temporal squaring for the normalized 2rev10 carry stencil.

The helper computes a finite causal cone for ``T²``. Perfect binary tiles are
interned by their exact digit children inside one invocation, so distinct SLP
grammars for the same bounded source window share semantic tiles. Temporary
tile references are not retained across calls. This is a finite successor
constructor, not an all-depth period certificate.
"""

from __future__ import annotations

from collections.abc import Callable, MutableMapping
from contextlib import AbstractContextManager
from typing import TYPE_CHECKING, Protocol, cast

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.slp_walks import symbol_at
from number_compiler.arithmetic.automata.temporal_cone import (
    CarrySpacetimePower,
    TemporalSquarePublicationFailed,
    TemporalSquareScratchCapacityRefused,
    TemporalSquareScratchReservation,
    TemporalSquareStats,
)
from number_compiler.resources.metric_keys import double_reverse as double_reverse_keys
from number_compiler.resources.owned_memo import LedgerReservation

from .stencil_moore import f_eight_cell, f_port_cell
from .temporal_packed_diagonal import (
    PACKED_DIAGONAL_MIN_STEPS,
    publish_packed_diagonal,
    record_square_work,
)

if TYPE_CHECKING:
    from .source_adapter import DoubleReverseSourceAdapter


_MAX_CELLS = 4096
_MAX_T2_STEPS = 1024
_MAX_LARGE_PACKED_T2_STEPS = 16384
_SHORT_RING_MIN_STEPS: int | None = None


def _try_short_ring_cone(
    arena: LedgerSLPArena,
    root: int,
    steps: int,
    scratch: TemporalSquareScratchReservation,
    on_source_task: Callable[[bool], None] | None,
    account_semantic_metrics: bool,
) -> tuple[int, TemporalSquareStats] | None:
    """Use a complete repeated one/two-digit halo for a centered F action."""
    node = arena.nodes[root]
    if (
        _SHORT_RING_MIN_STEPS is None
        or steps < _SHORT_RING_MIN_STEPS
        or node.kind != "REPEAT"
        or arena.ledger.max_nodes is not None
        or arena.ledger.max_cache_entries is not None
    ):
        return None
    width = arena.nodes[node.child].length
    if width not in (1, 2) or not scratch.try_acquire(32, 32):
        return None
    checkpoint = len(arena.nodes)
    try:
        from number_compiler.arithmetic.carry.decimal_ring_action import (
            centered_short_ring,
        )

        motif = tuple(symbol_at(arena, node.child, index) for index in range(width))
        target = centered_short_ring(motif, 2, steps)
        phase = steps % width
        target = target[phase:] + target[:phase]
        if on_source_task is not None:
            for _ in range(width):
                on_source_task(True)
        scratch.use_exact_growth()
        result = arena.repeat(arena.word(target), 2 * steps // width)
        if arena.nodes[result].length != 2 * steps:
            raise AssertionError("short-ring cone changed the output width")
        stats = TemporalSquareStats(0, 0, 0, width, 0)
        if account_semantic_metrics:
            record_square_work(arena, stats)
            arena.ledger.bump(double_reverse_keys.DOUBLE_REVERSE_F_MODULAR_RING_POWERS)
        return result, stats
    except BaseException as error:
        if len(arena.nodes) > checkpoint:
            try:
                arena.rollback_unpublished_suffix(checkpoint)
            except BaseException as cleanup_error:
                raise error from cleanup_error
        raise
    finally:
        scratch.release(32, 32)


def temporal_square_cone(
    arena: LedgerSLPArena,
    root: int,
    steps: int,
    *,
    scratch_owner: int,
    max_cells: int = _MAX_CELLS,
    on_source_task: Callable[[bool], None] | None = None,
    on_cone_visit: Callable[[bool], None] | None = None,
    on_tile_pair: Callable[[], None] | None = None,
    account_semantic_metrics: bool = False,
) -> tuple[int, TemporalSquareStats]:
    """Compute an exact ``T²`` cone from one complete ``4*steps`` causal halo."""
    if type(arena) is not LedgerSLPArena:
        raise TypeError("temporal square requires its exact ledgered SLP arena")
    if type(steps) is not int or steps < 1 or steps & (steps - 1):
        raise ValueError("temporal square requires a positive dyadic horizon")
    if steps > _MAX_T2_STEPS:
        raise ValueError("temporal square horizon exceeds the admitted bound")
    if type(max_cells) is not int or max_cells < 4 or max_cells > _MAX_CELLS:
        raise ValueError("temporal square cell bound is invalid")
    if type(scratch_owner) is not int or scratch_owner < 0:
        raise ValueError("temporal square scratch owner is invalid")
    if type(account_semantic_metrics) is not bool:
        raise TypeError("semantic metrics selector must be Boolean")
    if type(root) is not int or not 0 <= root < len(arena.nodes):
        raise ValueError("temporal square source root is invalid")
    arena.empty()
    source_width = arena.nodes[root].length
    if source_width != 4 * steps or source_width > max_cells:
        raise ValueError("temporal square source is not its complete admitted halo")

    if _SHORT_RING_MIN_STEPS is not None:
        checkpoint = len(arena.nodes)
        short_ring: tuple[int, TemporalSquareStats] | None = None
        try:
            with TemporalSquareScratchReservation(
                LedgerReservation(arena.ledger, scratch_owner)
            ) as scratch:
                short_ring = _try_short_ring_cone(
                    arena,
                    root,
                    steps,
                    scratch,
                    on_source_task,
                    account_semantic_metrics,
                )
        except BaseException as error:
            if short_ring is not None and len(arena.nodes) > checkpoint:
                try:
                    arena.rollback_unpublished_suffix(checkpoint)
                except BaseException as cleanup_error:
                    raise error from cleanup_error
            raise
        if short_ring is not None:
            return short_ring

    reservation = LedgerReservation(arena.ledger, scratch_owner)
    with TemporalSquareScratchReservation(reservation) as scratch:
        packed_attempt: TemporalSquareStats | None = None
        if steps >= PACKED_DIAGONAL_MIN_STEPS:
            stats = TemporalSquareStats(0, 0, 0, 0, 0)
            publication_checkpoint = len(arena.nodes)
            published_root: int | None = None
            try:
                packed_result = publish_packed_diagonal(
                    arena,
                    root,
                    steps,
                    scratch,
                    on_source_task,
                    stats,
                )
                published_root = packed_result[0]
                return packed_result
            except TemporalSquareScratchCapacityRefused:
                if len(arena.nodes) != publication_checkpoint:
                    raise AssertionError(
                        "packed scratch refusal occurred after output publication"
                    ) from None
                # Release packed scratch before using the exact semantic path.
                scratch.release_unused_capacity()
                packed_attempt = stats
            finally:
                if account_semantic_metrics and packed_attempt is None:
                    # Packed work counts source visits and row transforms.
                    try:
                        record_square_work(arena, stats)
                    except BaseException as record_error:
                        if (
                            published_root is not None
                            and len(arena.nodes) > publication_checkpoint
                        ):
                            try:
                                arena.rollback_unpublished_suffix(
                                    publication_checkpoint
                                )
                            except BaseException as cleanup_error:
                                raise cleanup_error from record_error
                        raise
        try:
            power = CarrySpacetimePower(
                scratch,
                on_cone_visit,
                on_tile_pair,
                four_cell_action=f_port_cell,
                eight_cell_action=f_eight_cell,
            )
        except BaseException:
            if account_semantic_metrics and packed_attempt is not None:
                record_square_work(arena, packed_attempt)
            raise
        publication_checkpoint = len(arena.nodes)
        published_semantic_root: int | None = None
        try:
            source = power.compile_slp(
                arena,
                root,
                max_cells,
                on_source_task,
            )
            scratch.release_unused_capacity()
            center = power.middle(source)
            scratch.use_exact_growth()
            publication_checkpoint = len(arena.nodes)
            result = power.publish(arena, center)
            if arena.nodes[result].length != source_width // 2:
                try:
                    arena.rollback_unpublished_suffix(publication_checkpoint)
                except BaseException as cleanup_error:
                    raise AssertionError(
                        "temporal cone output width changed and rollback failed"
                    ) from cleanup_error
                raise AssertionError("temporal cone output has the wrong width")
            published_semantic_root = result
            stats = power.stats
            if packed_attempt is not None:
                stats.source_traversal_tasks += packed_attempt.source_traversal_tasks
                stats.packed_row_evaluations += packed_attempt.packed_row_evaluations
                stats.packed_row_operand_bits += packed_attempt.packed_row_operand_bits
                stats.packed_output_digit_visits += (
                    packed_attempt.packed_output_digit_visits
                )
            return result, stats
        finally:
            try:
                if account_semantic_metrics:
                    # Record partial/completed work before dropping the graph.
                    try:
                        record_square_work(
                            arena, power.stats, packed_attempt, include_semantic=True
                        )
                    except BaseException as record_error:
                        if (
                            published_semantic_root is not None
                            and len(arena.nodes) > publication_checkpoint
                        ):
                            try:
                                arena.rollback_unpublished_suffix(
                                    publication_checkpoint
                                )
                            except BaseException as cleanup_error:
                                raise cleanup_error from record_error
                            published_semantic_root = None
                        raise
            finally:
                try:
                    # Tracebacks retain frames, so clear the DAG on failures.
                    power.release_temporary_storage()
                except BaseException as cleanup_error:
                    if (
                        published_semantic_root is not None
                        and len(arena.nodes) > publication_checkpoint
                    ):
                        try:
                            arena.rollback_unpublished_suffix(publication_checkpoint)
                        except BaseException as rollback_error:
                            raise rollback_error from cleanup_error
                    raise


def try_publish_square_cone(
    arena: LedgerSLPArena,
    root: int,
    steps: int,
    scratch_owner: int,
    memo: MutableMapping[tuple[int, int], int],
) -> int | None:
    """Publish a completed cone atomically into its owning memo."""
    checkpoint = len(arena.nodes)
    result = try_source_bound_square_cone(arena, root, steps, scratch_owner)
    if result is not None:
        try:
            memo[(root, steps)] = result
        except BaseException as error:
            try:
                arena.rollback_unpublished_suffix(checkpoint)
            except BaseException as cleanup_error:
                raise error from cleanup_error
            raise
    return result


def try_source_bound_square_cone(
    arena: LedgerSLPArena,
    root: int,
    steps: int,
    scratch_owner: int,
) -> int | None:
    """Publish one exact cone; ``None`` declines before packed output publication."""
    if type(steps) is not int or steps < 1 or steps & (steps - 1):
        raise ValueError("source-bound cone requires a positive dyadic horizon")
    if steps > _MAX_T2_STEPS:
        if steps > _MAX_LARGE_PACKED_T2_STEPS:
            return None
        if type(arena) is not LedgerSLPArena:
            raise TypeError("source-bound cone requires its ledgered SLP arena")
        arena.empty()
        if type(root) is not int or not 0 <= root < len(arena.nodes):
            raise ValueError("source-bound cone root is invalid")
        if arena.nodes[root].length != 4 * steps:
            raise ValueError("source-bound cone needs its complete causal halo")
        if type(scratch_owner) is not int or scratch_owner < 0:
            raise ValueError("source-bound cone scratch owner is invalid")
        checkpoint = len(arena.nodes)
        stats = TemporalSquareStats(0, 0, 0, 0, 0)
        published: int | None = None
        work_recorded = False
        try:
            with TemporalSquareScratchReservation(
                LedgerReservation(arena.ledger, scratch_owner)
            ) as scratch:
                short_ring = _try_short_ring_cone(
                    arena, root, steps, scratch, None, True
                )
                if short_ring is not None:
                    published = short_ring[0]
                    work_recorded = True
                else:
                    try:
                        published, _ = publish_packed_diagonal(
                            arena,
                            root,
                            steps,
                            scratch,
                            None,
                            stats,
                        )
                    except TemporalSquareScratchCapacityRefused:
                        if len(arena.nodes) != checkpoint:
                            raise AssertionError(
                                "packed scratch refusal occurred after publication"
                            ) from None
                        work_recorded = True
                        record_square_work(arena, stats)
                        return None
                    work_recorded = True
                    record_square_work(arena, stats)
        except BaseException as error:
            if not work_recorded:
                try:
                    record_square_work(arena, stats)
                except BaseException as record_error:
                    raise error from record_error
            if published is not None and len(arena.nodes) > checkpoint:
                try:
                    arena.rollback_unpublished_suffix(checkpoint)
                except BaseException as cleanup_error:
                    raise error from cleanup_error
            raise
        return published

    publication_checkpoint = len(arena.nodes)

    try:
        result, _statistics = temporal_square_cone(
            arena,
            root,
            steps,
            scratch_owner=scratch_owner,
            max_cells=_MAX_CELLS,
            account_semantic_metrics=True,
        )
    except TemporalSquareScratchCapacityRefused:
        if len(arena.nodes) != publication_checkpoint:
            raise AssertionError(
                "scratch refusal occurred after temporal cone publication"
            ) from None
        return None

    return result


__all__ = [
    "TemporalSquarePublicationFailed",
    "TemporalSquareScratchCapacityRefused",
    "temporal_square_cone",
    "try_publish_square_cone",
    "try_source_bound_square_cone",
    "try_native_reflected_endpoint",
]


class _ReflectedMultiply(Protocol):
    def multiply(self, source: str, ticks: int) -> str: ...


def try_native_reflected_endpoint(
    arena: LedgerSLPArena, root: int, steps: int, phase: int, scratch_owner: int
) -> int | None:
    """Optionally publish one bounded, source-checked C0 reflected endpoint."""
    import os

    if os.environ.get("NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY") != "1":
        return None
    return _native_reflected_endpoint(arena, root, steps, phase, scratch_owner)


def _reflected_kernel() -> _ReflectedMultiply | None:
    from number_compiler.kernels import reflected_multiply_module

    return cast(_ReflectedMultiply | None, reflected_multiply_module())


def _issued_source_suffix(
    adapter: DoubleReverseSourceAdapter, ticks: int
) -> int | None:
    """Read an existing complete source action without acquiring a new prefix."""
    adapter.image_source_for(adapter.source)
    engine = adapter.temporal_hashlife
    entry = engine.source_prefix()
    if (
        entry is None
        or entry.physical_steps > 16
        or entry.certified_phase is None
        or ticks <= entry.physical_steps
        or (ticks - entry.physical_steps) % 2
    ):
        return None
    steps = (ticks - entry.physical_steps) // 2
    if steps > engine.max_steps:
        return None
    root = engine.root_of(entry.target)
    action = engine.lookup_endpoint_action(root, steps, entry.certified_phase)
    if action is None:
        return None
    adapter.ledger.check_capacity()
    target = engine.root_of(action.target)
    if adapter.width_bits(adapter.arena.nodes[target].length) > adapter.max_state_bits:
        return None
    return target


def try_native_source_suffix(
    adapter: DoubleReverseSourceAdapter, ticks: int
) -> int | None:
    """Bind one native endpoint to the authenticated C0 suffix of the initial source."""
    import os

    from .temporal_hashlife_types import UncertifiedPointedStencilError

    if os.environ.get("NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY", "1") != "1":
        return None
    ledger = adapter.ledger
    if ledger.max_nodes is not None or ledger.max_cache_entries is not None:
        # A complete receipt can be reused without acquiring bounded native
        # scratch. A miss retains the existing bounded fallback.
        if type(ticks) is int and 0 <= ticks <= adapter.max_steps:
            return _issued_source_suffix(adapter, ticks)
        return None
    engine = adapter.temporal_hashlife
    entry = engine.source_prefix()
    already_admitted = (
        type(ticks) is int
        and 0 <= ticks <= adapter.max_steps
        and entry is not None
        and entry.physical_steps <= 16
        and entry.certified_phase is not None
        and ticks > entry.physical_steps
        and (ticks - entry.physical_steps) % 2 == 0
    )
    native = None
    if already_admitted:
        ledger.bump(double_reverse_keys.DOUBLE_REVERSE_POINTED_BORDER_ENTRY_CACHE_HITS)
    else:
        native = _reflected_kernel()
        if native is None:
            return None
        try:
            entry = adapter.certified_prefix_entry(
                ticks, max_prefix=16, require_even_remainder=True
            )
        except UncertifiedPointedStencilError:
            return None
    if entry is None:
        raise AssertionError("admitted reflected suffix lost its prefix")
    phase = entry.certified_phase
    if phase is None or (
        not already_admitted and engine.validate_source_prefix(entry) is not entry
    ):
        raise ValueError("native reflected suffix requires its issued border")
    root = engine.root_of(entry.target)
    remaining = ticks - entry.physical_steps
    if remaining <= 0 or remaining % 2:
        raise ValueError("issued reflected suffix has the wrong physical clock")
    steps = remaining // 2
    if steps <= engine.max_steps:
        action = engine.lookup_endpoint_action(root, steps, phase)
        if action is not None:
            cached_root = engine.root_of(action.target)
            width = adapter.arena.nodes[cached_root].length
            if adapter.width_bits(width) <= adapter.max_state_bits:
                return cached_root
            return None
    if native is None:
        native = _reflected_kernel()
        if native is None:
            return None
    checkpoint = len(adapter.arena.nodes)
    result = _native_reflected_endpoint(
        adapter.arena,
        root,
        steps,
        phase,
        adapter.scratch_owner,
        native,
        suffix_width_admitted=lambda width: (
            adapter.width_bits(width) <= adapter.max_state_bits
        ),
    )
    if result is not None and steps <= engine.max_steps:
        try:
            engine.issue_endpoint_action(root, result, steps, phase)
        except BaseException:
            adapter.arena.rollback_unpublished_suffix(checkpoint)
            raise
    return result


def try_native_root_endpoint(
    adapter: DoubleReverseSourceAdapter, ticks: int
) -> int | None:
    """Try a bounded native endpoint on the exact original source."""
    import os
    import platform

    from number_compiler.kernels import (
        REFLECTED_ROOT_MIN_TICKS,
        REFLECTED_ROOT_X86_MAX_TICKS,
    )

    if type(ticks) is not int or not 0 <= ticks <= adapter.max_steps:
        raise ValueError("native reflected root exceeds its admitted horizon")
    native_arm = platform.machine().lower() in {"arm64", "aarch64"}
    if (
        REFLECTED_ROOT_MIN_TICKS
        <= ticks
        <= (8192 if native_arm else REFLECTED_ROOT_X86_MAX_TICKS)
        and 0 < adapter.source.seed.bit_length() <= 16
    ):
        result = try_native_source_suffix(adapter, ticks)
        if result is not None:
            return result
    if (
        ticks < 4096
        or os.environ.get("NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY", "1") != "1"
        or not native_arm
    ):
        return None
    # The source owner may already hold the complete physical suffix action,
    # including its exact inlet phase. Check it before converting the seed or
    # opening a native diagonal; a miss retains the existing route.
    if adapter.source.seed.bit_length() > 16:
        result = _issued_source_suffix(adapter, ticks)
        if result is not None:
            return result
    from number_compiler.arithmetic.carry.native_reverse_actions import (
        diagonal_endpoint,
    )

    checkpoint = len(adapter.arena.nodes)
    try:
        return diagonal_endpoint(
            adapter.ledger,
            adapter.scratch_owner,
            adapter.source.seed,
            2,
            ticks,
            adapter.max_state_bits,
            lambda digits, _work: adapter.arena.word(
                bytes(ord(digit) - 48 for digit in digits)
            ),
        )
    except BaseException as error:
        if len(adapter.arena.nodes) > checkpoint:
            try:
                adapter.arena.rollback_unpublished_suffix(checkpoint)
            except BaseException as cleanup_error:
                raise error from cleanup_error
        raise


def native_root_transaction(
    adapter: DoubleReverseSourceAdapter,
) -> AbstractContextManager[None]:
    """Keep candidate roots and issued authorities provisional through publication."""
    return adapter.temporal_hashlife.endpoint_transaction()


def _native_reflected_endpoint(
    arena: LedgerSLPArena,
    root: int,
    steps: int,
    phase: int,
    scratch_owner: int,
    native: _ReflectedMultiply | None = None,
    *,
    suffix_width_admitted: Callable[[int], bool] | None = None,
) -> int | None:
    from contextlib import ExitStack, closing

    from number_compiler.arithmetic.automata.slp_walks import iter_symbols
    from number_compiler.arithmetic.contracts.block_effect import (
        BlockContextBudgetExceeded,
    )

    from .temporal_hashlife_borders import edge_phase, growth_ports

    ticks = 2 * steps
    width = arena.nodes[root].length
    if not 128 <= ticks <= 8192 or not 4 <= width <= 32 * ticks:
        return None
    ledger = arena.ledger
    if ledger.max_nodes is not None or ledger.max_cache_entries is not None:
        return None
    if native is None:
        native = _reflected_kernel()
        if native is None:
            return None
    from number_compiler.arithmetic.carry.native_reverse_actions import (
        rev10_scratch_slots,
    )

    slots = rev10_scratch_slots(width, ticks, 3)
    if slots > 64 * 1024 * 1024:
        return None
    left, right = growth_ports(phase, steps)
    final_width = width + left + right
    if suffix_width_admitted is not None and not suffix_width_admitted(final_width):
        return None
    checkpoint = len(arena.nodes)
    try:
        with ExitStack() as stack:
            try:
                stack.enter_context(
                    ledger.reservation(scratch_owner, nodes=slots, entries=slots)
                )
            except BlockContextBudgetExceeded:
                return None
            with closing(
                iter_symbols(arena, root, ledger=ledger, owner=scratch_owner)
            ) as source:
                digits = bytes(source)
            if len(digits) != width or any(digit > 9 for digit in digits):
                raise ValueError("native reflected source width or digit mismatch")
            if edge_phase((digits[0], digits[1]), (digits[-2], digits[-1])) != phase:
                raise ValueError("native reflected source has another issued phase")
            word = bytes(digit + 48 for digit in digits).decode("ascii")
            import os

            front: (
                Callable[[str, int], tuple[str, int, int, int, int, int, int]] | None
            ) = getattr(native, "multiply_front_profiled", None)
            profiled: Callable[[str, int], tuple[str, int]] | None = getattr(
                native, "multiply_profiled", None
            )
            macro: Callable[[str, int], tuple[str, int, tuple[int, ...]]] | None = (
                getattr(native, "multiply_macro_profiled", None)
            )
            macro_counts: tuple[int, ...] | None = None
            word_updates = 0
            front_columns = 0
            front_probes = 0
            train_columns = 0
            train_words_skipped = 0
            train_ready_lookups = 0
            if (
                os.environ.get("NUMBER_COMPILER_ENABLE_REV10_DENSE") == "1"
                and os.environ.get("NUMBER_COMPILER_ENABLE_REV10_FRONT") == "1"
                and callable(front)
            ):
                (
                    result,
                    word_updates,
                    front_columns,
                    front_probes,
                    train_columns,
                    train_words_skipped,
                    train_ready_lookups,
                ) = front(word, ticks)
            elif (
                os.environ.get("NUMBER_COMPILER_ENABLE_REV10_DENSE") == "1"
                and os.environ.get("NUMBER_COMPILER_REV10_MACRO") == "1"
                and callable(macro)
            ):
                result, word_updates, macro_counts = macro(word, ticks)
            elif os.environ.get(
                "NUMBER_COMPILER_ENABLE_REV10_DENSE"
            ) == "1" and callable(profiled):
                result, word_updates = profiled(word, ticks)
            else:
                result = native.multiply(word, ticks)
            if (
                type(word_updates) is not int
                or word_updates < 0
                or type(front_columns) is not int
                or front_columns < 0
                or type(front_probes) is not int
                or front_probes < 0
                or type(train_columns) is not int
                or train_columns < 0
                or type(train_words_skipped) is not int
                or train_words_skipped < 0
                or type(train_ready_lookups) is not int
                or train_ready_lookups < 0
                or train_columns > front_columns
                or train_ready_lookups > width + ticks
                or front_probes > width + ticks
            ):
                raise ValueError("native reflected work count is invalid")
            if macro_counts is not None:
                from number_compiler.arithmetic.carry.native_reverse_actions import (
                    record_macro_work,
                )

                record_macro_work(
                    ledger, macro_counts, slots, steps=ticks, word_updates=word_updates
                )
            if word_updates:
                ledger.bump(
                    double_reverse_keys.DOUBLE_REVERSE_NATIVE_DENSE_WORD_UPDATES,
                    word_updates,
                )
                ledger.bump(double_reverse_keys.DOUBLE_REVERSE_NATIVE_DENSE_ENDPOINTS)
            if train_columns:
                ledger.bump(
                    double_reverse_keys.DOUBLE_REVERSE_NATIVE_TRAIN_COLUMNS,
                    train_columns,
                )
            if train_words_skipped:
                ledger.bump(
                    double_reverse_keys.DOUBLE_REVERSE_NATIVE_TRAIN_SKIPPED_WORDS,
                    train_words_skipped,
                )
            if train_ready_lookups:
                ledger.bump(
                    double_reverse_keys.DOUBLE_REVERSE_NATIVE_TRAIN_READY_LOOKUPS,
                    train_ready_lookups,
                )
            if front_probes:
                ledger.bump(
                    double_reverse_keys.DOUBLE_REVERSE_NATIVE_FRONT_PROBES, front_probes
                )
            if front_columns:
                ledger.bump(
                    double_reverse_keys.DOUBLE_REVERSE_NATIVE_FRONT_COLUMNS,
                    front_columns,
                )
            if (
                type(result) is not str
                or not result.isascii()
                or not result.isdecimal()
                or len(result) != final_width
                or edge_phase(divmod(int(result[:2]), 10), divmod(int(result[-2:]), 10))
                != (phase + 2 * steps) % 4
            ):
                raise ValueError("native reflected endpoint changed its issued borders")
            target = arena.word(tuple(ord(char) - 48 for char in result))
            if suffix_width_admitted is not None:
                ledger.bump(
                    double_reverse_keys.DOUBLE_REVERSE_NATIVE_SUFFIX_TICKS, ticks
                )
                ledger.bump(
                    double_reverse_keys.DOUBLE_REVERSE_REPRESENTED_GROWTH_CELLS,
                    left + right,
                )
            return target
    except BaseException:
        arena.rollback_unpublished_suffix(checkpoint)
        raise
