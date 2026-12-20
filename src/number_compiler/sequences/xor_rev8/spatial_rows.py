"""Bounded physical octal rows assembled from ordered spatial actions."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field
from itertools import chain, repeat

from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.slp import SLPNode
from number_compiler.arithmetic.automata.slp_walks import iter_symbols, symbol_at
from number_compiler.arithmetic.carry.octal_spatial_action import (
    OctalBlockResult,
    OctalSpatialAction,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields.radix import (
    packed_octal_digits,
    value_from_lsd_digits,
)
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.lifecycle import cleanup_all
from number_compiler.resources.output_stream_metrics import closing_output_stream
from number_compiler.resources.owned_memo import LedgerReservation

from .reflected_grammar import keep_low_columns, pair_reflected_word

_SOURCE_COLLAR = 32
_MAX_SOURCE_MOTIF_WIDTH = 16
_AUTO_MOTIF_WIDTH = 8
_SOURCE_DIGITS = "xor_rev8_spatial_source_digits"
_PHYSICAL_ROWS = "xor_rev8_spatial_physical_rows"
_BAND_DIGITS = "xor_rev8_spatial_band_digits"
_ENDPOINT_BUILDS = "xor_rev8_spatial_endpoint_builds"
_WIDTH_ZERO_HITS = "xor_rev8_width_zero_hits"


def advance_spatial_word(
    arena: LedgerSLPArena,
    action: OctalSpatialAction,
    root: int,
    scratch: int,
) -> int:
    """Advance one actual row, including high carry and physical normalization."""
    if action.arena is not arena:
        raise ValueError("octal row action belongs to another arena")
    cached = action.physical_successor(root)
    if cached is not None:
        return cached
    node = arena.nodes[root]
    if action.multiplier == 3 and node.kind == "REPEAT":
        child = arena.nodes[node.child]
        if child.length == 4 and tuple(
            symbol_at(arena, node.child, i) for i in range(4)
        ) == (2, 1, 5, 6):
            from .width_relation import physical_next_width

            width, head = physical_next_width(arena, root, scratch)
            if (width, head) == (1, 0):
                arena.ledger.bump(_WIDTH_ZERO_HITS)
                return arena.terminal(0)
    paired_products = action.multiplier == 93
    from .interval_reflection import fold_pair_intervals

    def fold(
        work: LedgerReservation,
        leaf: Callable[
            [tuple[int, ...], tuple[int, ...]], tuple[OctalBlockResult, ...]
        ],
        combine: Callable[
            [tuple[OctalBlockResult, ...], tuple[OctalBlockResult, ...]],
            tuple[OctalBlockResult, ...],
        ],
        repeat: Callable[
            [tuple[OctalBlockResult, ...], int], tuple[OctalBlockResult, ...]
        ],
    ) -> tuple[OctalBlockResult, ...] | None:
        return fold_pair_intervals(
            arena,
            root,
            work,
            scratch,
            max_ranges=4096,
            leaf_width=20,
            leaf=leaf,
            combine=combine,
            repeat=repeat,
        )

    output = action.apply_physical_intervals(root, fold)
    if output is None:
        reflected_pairs = pair_reflected_word(arena, root, scratch)
        inlet = (0, 0) if paired_products else (0,)
        output = action.apply(reflected_pairs, inlet)
    high = output.carry[0] ^ output.carry[1] if paired_products else output.carry[0]
    if high:
        suffix = arena.terminal(high % 8)
        if high >= 8:
            suffix = arena.concat(suffix, arena.terminal(high // 8))
        result = arena.concat(output.root, suffix)
    elif not output.extent:
        result = arena.terminal(0)
    else:
        result = keep_low_columns(arena, output.root, output.extent, scratch)
    action.remember_physical_successor(root, result, output)
    return result


def _bit_length(arena: LedgerSLPArena, root: int) -> int:
    width = arena.nodes[root].length
    return 3 * (width - 1) + symbol_at(arena, root, width - 1).bit_length()


@dataclass(frozen=True, slots=True)
class SpatialOctalWord:
    """A normalized physical row kept in its authenticated grammar."""

    arena: LedgerSLPArena
    action: OctalSpatialAction
    root: int
    scratch: int
    _generation: int = field(init=False, repr=False)
    _node: SLPNode = field(init=False, repr=False)

    def __post_init__(self) -> None:
        object.__setattr__(self, "_generation", self.arena.node_id_generation)
        object.__setattr__(self, "_node", self.arena.nodes[self.root])

    def _check_root(self) -> None:
        self.arena.empty()
        if (
            self.arena.node_id_generation != self._generation
            or not 0 <= self.root < len(self.arena.nodes)
            or self.arena.nodes[self.root] is not self._node
        ):
            raise ValueError("octal spatial word lost its source binding")

    @property
    def bit_length(self) -> int:
        self._check_root()
        return _bit_length(self.arena, self.root)

    def band(self, start: int, count: int) -> tuple[int, ...]:
        self._check_root()
        width = self.arena.nodes[self.root].length
        self.arena.ledger.bump(_BAND_DIGITS, count)
        if start >= width:
            return (0,) * count
        take = min(count, width - start)
        with closing_output_stream(
            iter_symbols(
                self.arena,
                self.root,
                begin=start,
                end=start + take,
                ledger=self.arena.ledger,
                owner=self.scratch,
            )
        ) as digits:
            return tuple(chain(digits, repeat(0, count - take)))

    def value(self) -> int:
        self._check_root()
        self.arena.ledger.bump(_ENDPOINT_BUILDS)
        with closing_output_stream(
            iter_symbols(
                self.arena, self.root, ledger=self.arena.ledger, owner=self.scratch
            )
        ) as digits:
            return value_from_lsd_digits(digits, 8)


def issue_spatial_word(
    seed: int,
    ticks: int,
    multiplier: int,
    max_state_bits: int,
    ledger: ResourceLedger,
    scratch: int,
    *,
    automatic: bool,
) -> SpatialOctalWord | None:
    """Admit a repeated interior and compose a bounded number of physical rows."""
    width = (seed.bit_length() + 2) // 3
    arena = None
    action = None
    try:
        with ledger.reservation(scratch, nodes=4 * width):
            digits = packed_octal_digits(seed)
            middle = digits[_SOURCE_COLLAR:-_SOURCE_COLLAR]
            period = next(
                (
                    size
                    for size in range(1, _MAX_SOURCE_MOTIF_WIDTH + 1)
                    if middle[size:] == middle[:-size]
                ),
                None,
            )
            ledger.bump(_SOURCE_DIGITS, width)
            if period is None:
                return None
            begin, end = _SOURCE_COLLAR, width - _SOURCE_COLLAR
            while begin and digits[begin - 1] == digits[begin + period - 1]:
                begin -= 1
            while end < width and digits[end] == digits[end - period]:
                end += 1
            if automatic and (period > _AUTO_MOTIF_WIDTH or begin + width - end > 32):
                return None
            arena = LedgerSLPArena(ledger, "xor-rev8-spatial", "xor_rev8")
            repeats, remainder = divmod(end - begin, period)
            prefix = arena.word(digits[:begin])
            body = arena.repeat(arena.word(digits[begin : begin + period]), repeats)
            suffix = arena.word(digits[end - remainder :])
            root = arena.concat_many((prefix, body, suffix))
        action = OctalSpatialAction(arena, multiplier)
        for _ in range(ticks):
            root = advance_spatial_word(arena, action, root, scratch)
            ledger.bump(_PHYSICAL_ROWS)
            if _bit_length(arena, root) > max_state_bits:
                raise BlockContextBudgetExceeded(
                    "XOR reversal intermediate state exceeds --max-state-bits"
                )
    except BaseException as exc:
        cleanup_all(
            operation
            for operation in (
                action.dispose if action is not None else None,
                arena.dispose if arena is not None else None,
            )
            if operation is not None
        )
        if isinstance(exc, BlockContextBudgetExceeded):
            return None
        raise
    return SpatialOctalWord(arena, action, root, scratch)
