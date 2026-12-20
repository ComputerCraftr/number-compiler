"""Early canonical cache for Collatz 2-adic germ transitions.

This module owns the cache boundary between exact frame normalization and
valuation/event emission.  Matching rational-root prefixes are quotient gauge:
they are removed before lookup and returned only as valuation actions.
"""

from __future__ import annotations

from collections.abc import MutableMapping
from dataclasses import dataclass
from typing import Final
from weakref import ReferenceType, ref

from number_compiler.arithmetic.automata.program_word import (
    EMPTY,
    SourceWord,
    source_word_key,
)
from number_compiler.arithmetic.automata.symmetry_powering import (
    BinaryLiftEngine,
    BinaryLiftMetrics,
)
from number_compiler.arithmetic.contracts.input_validation import is_runtime_instance
from number_compiler.arithmetic.fields.morphism_core import AffineCocycle
from number_compiler.arithmetic.fields.two_adic import v2_positive
from number_compiler.resources.ledger import OwnedMemo, ResourceLedger
from number_compiler.sequences.collatz.carry_boundary.frame import (
    CollatzAffineSuffixAdvance,
    CollatzAffineSuffixGerm,
)
from number_compiler.sequences.collatz.carry_boundary.power import (
    CollatzEventArena,
    CollatzEventNode,
)
from number_compiler.sequences.collatz.execution.root_germs import (
    PadicAngularBoundaryGerm,
    RationalPadicRootGerm,
    RationalPadicRootMismatch,
)

COLLATZ_GERM_FIXED_TAG: Final[str] = "collatz-germ-fixed-v2"
GERM_TRANSITION_LIMIT: Final[int] = 4096
DIRECT_JUMP_LIMIT: Final[int] = 16384
EVENT_ENGINE_LIMIT: Final[int] = 16
EVENT_JUMP_LIMIT: Final[int] = 256


@dataclass(frozen=True, slots=True)
class _CanonicalCollatzTransition:
    valuation: int
    target_multiplier: int
    target_offset: int
    target_suffix: SourceWord
    root: RationalPadicRootGerm | None
    mismatch: RationalPadicRootMismatch | None


@dataclass(frozen=True, slots=True)
class _CollatzTransitionAction:
    logical_steps: int
    valuation_offset: int
    fixed_v2: int
    matched_quarters: int
    original_root: RationalPadicRootGerm | None


@dataclass(frozen=True, slots=True)
class CollatzGermPowerAdvance:
    target: CollatzAffineSuffixGerm
    events: int
    valuation_sum: int
    lift_metrics: BinaryLiftMetrics


@dataclass(frozen=True, slots=True)
class CollatzGermEventPowerAdvance:
    target: CollatzAffineSuffixGerm
    events: int
    root: CollatzEventNode
    lift_metrics: BinaryLiftMetrics


class _OwnedKeySet:
    """Minimal set facade over a ledger-owned memo."""

    __slots__ = ("_memo",)

    def __init__(self, memo: OwnedMemo[tuple[object, ...], None]) -> None:
        self._memo = memo

    def add(self, key: tuple[object, ...], *, capacity: int | None = None) -> None:
        if (
            capacity is not None
            and key not in self._memo
            and len(self._memo) >= capacity
        ):
            del self._memo[next(iter(self._memo))]
        self._memo[key] = None

    def __contains__(self, key: object) -> bool:
        return key in self._memo

    def __len__(self) -> int:
        return len(self._memo)


class CollatzGermTransitionCache:
    """Early cache over normalized algebraic Collatz frame state.

    The cache key is formed *before* a root boundary is generated.  Complete
    low runs that agree with the pulled-back rational root are removed as a
    gauge action.  Their only retained effect is a valuation offset.  Thus two
    sources that differ only by an arbitrarily long matching frame share the
    same expensive boundary transition instead of first emitting different
    valuations and meeting later in ``CollatzEventArena``. Standalone callers
    use a bounded working set; request-local callers use their supplied ledger
    budget and do not evict the transition records of their admission trace.
    """

    @property
    def resource_ledger(self) -> ResourceLedger:
        """Read the resource owner, including for closed-state inspection."""
        return self._ledger

    __slots__ = (
        "__weakref__",
        "_allow_power",
        "_engine_owner",
        "_event_power_engines",
        "_ledger",
        "_power_engines",
        "_transition_capacity",
        "_raw_keys",
        "_raw_owner",
        "_value_owner",
        "_values",
        "hits",
        "lookups",
        "misses",
        "normalized_quarters",
    )

    def __init__(
        self,
        *,
        ledger: ResourceLedger | None = None,
        allow_power: bool = True,
    ) -> None:
        if type(allow_power) is not bool:
            raise TypeError("Collatz power-cache policy must be a boolean")
        supplied_ledger = ledger is not None
        if supplied_ledger and allow_power:
            raise ValueError("ledger-owned germ cache requires allow_power=False")
        ledger = ledger if ledger is not None else ResourceLedger()
        self._ledger = ledger
        self._allow_power = allow_power
        self._transition_capacity = None if supplied_ledger else GERM_TRANSITION_LIMIT
        prefix = f"collatz-germ-{len(ledger.inventory())}"
        self._raw_owner = ledger.register(
            prefix + "-raw-states", "runtime_query_state_memo"
        )
        self._value_owner = ledger.register(
            prefix + "-canonical-states", "runtime_query_state_memo"
        )
        self._engine_owner = ledger.register(
            prefix + "-event-power-engines", "runtime_query_state_memo"
        )
        self._values: MutableMapping[
            tuple[object, ...], _CanonicalCollatzTransition
        ] = OwnedMemo(ledger, self._value_owner)
        self._raw_keys: _OwnedKeySet = _OwnedKeySet(OwnedMemo(ledger, self._raw_owner))
        self.lookups = 0
        self.hits = 0
        self.misses = 0
        self.normalized_quarters = 0
        direct_owner = ledger.register(
            prefix + "-direct-power-engine", "runtime_query_state_memo"
        )
        self._power_engines: OwnedMemo[
            int, BinaryLiftEngine[CollatzAffineSuffixGerm, tuple[int, int]]
        ] = OwnedMemo(
            ledger, direct_owner, nodes_per_entry=DIRECT_JUMP_LIMIT + 1, evictable=True
        )
        self._event_power_engines: MutableMapping[
            int,
            tuple[
                ReferenceType[CollatzEventArena],
                BinaryLiftEngine[CollatzAffineSuffixGerm, CollatzEventNode],
            ],
        ] = OwnedMemo(
            ledger,
            self._engine_owner,
            nodes_per_entry=EVENT_JUMP_LIMIT + 1,
            evictable=True,
        )
        ledger.register_execution_root(self)

    @property
    def raw_state_count(self) -> int:
        return len(self._raw_keys)

    @property
    def canonical_state_count(self) -> int:
        return len(self._values)

    @property
    def algebraic_compression_ratio(self) -> float:
        return self.raw_state_count / max(1, self.canonical_state_count)

    @staticmethod
    def _transport(
        payload: _CanonicalCollatzTransition,
        action: _CollatzTransitionAction,
    ) -> CollatzAffineSuffixAdvance:
        target = CollatzAffineSuffixGerm(
            payload.target_multiplier,
            payload.target_offset,
            payload.target_suffix,
            action.logical_steps + 1,
        )
        mismatch = payload.mismatch
        if mismatch is not None and action.matched_quarters:
            mismatch = RationalPadicRootMismatch(
                mismatch.denominator_power,
                mismatch.matched_quarters + action.matched_quarters,
                mismatch.source_digit,
                mismatch.constant_at_mismatch,
            )
        return CollatzAffineSuffixAdvance(
            payload.valuation + action.valuation_offset,
            target,
            action.fixed_v2,
            action.original_root if payload.root is not None else None,
            mismatch,
        )

    def advance(self, germ: CollatzAffineSuffixGerm) -> CollatzAffineSuffixAdvance:
        if not is_runtime_instance(germ, CollatzAffineSuffixGerm):
            raise TypeError(type(germ))
        self.lookups += 1
        raw_key = germ.canonical_key
        normalized_added = 0

        if germ.multiplier == 0:
            key: tuple[object, ...] = ("collatz-germ-constant", germ.offset)
            action = _CollatzTransitionAction(germ.logical_steps, 0, 0, 0, None)

            def lower() -> _CanonicalCollatzTransition:
                numerator = 3 * germ.offset + 1
                valuation = v2_positive(numerator)
                return _CanonicalCollatzTransition(
                    valuation,
                    0,
                    numerator >> valuation,
                    EMPTY,
                    None,
                    None,
                )
        else:
            successor = germ.cocycle.then(
                AffineCocycle(3, 1),
                multiply=lambda a, b: a * b,
                add=lambda a, b: a + b,
            )
            alpha = successor.multiplier
            beta = successor.addend
            alpha_v2 = v2_positive(alpha)
            beta_v2 = v2_positive(beta)
            if beta_v2 < alpha_v2:
                key = (
                    COLLATZ_GERM_FIXED_TAG,
                    alpha,
                    beta,
                    source_word_key(germ.suffix),
                    germ.suffix.length,
                )
                action = _CollatzTransitionAction(
                    germ.logical_steps,
                    0,
                    beta_v2,
                    0,
                    None,
                )

                def lower() -> _CanonicalCollatzTransition:
                    return _CanonicalCollatzTransition(
                        beta_v2,
                        alpha >> beta_v2,
                        beta >> beta_v2,
                        germ.suffix,
                        None,
                        None,
                    )
            else:
                base_shift = alpha_v2
                odd_denominator = alpha >> base_shift
                h = germ.pow3_exponent(odd_denominator)
                root = RationalPadicRootGerm(h, beta >> base_shift)
                matched, normalized_root, normalized_suffix = (
                    root.normalize_matching_prefix_word(
                        germ.suffix,
                    )
                )
                normalized_added = matched
                key = (
                    "collatz-germ-root-boundary",
                    normalized_root.canonical_key,
                    source_word_key(normalized_suffix),
                    normalized_suffix.length,
                )
                action = _CollatzTransitionAction(
                    germ.logical_steps,
                    base_shift + 2 * matched,
                    base_shift,
                    matched,
                    root,
                )

                def lower() -> _CanonicalCollatzTransition:
                    mismatch, suffix = normalized_root.first_mismatch_word(
                        normalized_suffix
                    )
                    angular = PadicAngularBoundaryGerm.from_mismatch(
                        normalized_root, mismatch
                    )
                    return _CanonicalCollatzTransition(
                        angular.valuation,
                        angular.multiplier,
                        angular.offset,
                        suffix,
                        normalized_root,
                        mismatch,
                    )

        missing = False
        try:
            payload = self._values[key]
        except KeyError:
            payload = lower()
            missing = True
        else:
            self.hits += 1
        cap = self._transition_capacity
        raw_new = raw_key not in self._raw_keys
        self._ledger.check_capacity(
            entries=int(raw_new and (cap is None or len(self._raw_keys) < cap))
            + int(missing and (cap is None or len(self._values) < cap))
        )
        if missing:
            if cap is not None and len(self._values) >= cap:
                del self._values[next(iter(self._values))]
            self._values[key] = payload
            self.misses += 1
        self._raw_keys.add(raw_key, capacity=cap)
        self.normalized_quarters += normalized_added
        return self._transport(payload, action)

    @staticmethod
    def _algebraic_state(germ: CollatzAffineSuffixGerm) -> CollatzAffineSuffixGerm:
        return CollatzAffineSuffixGerm(
            germ.multiplier,
            germ.offset,
            germ.suffix,
            0,
        )

    def _lift_engine(
        self,
    ) -> BinaryLiftEngine[CollatzAffineSuffixGerm, tuple[int, int]]:
        if not self._allow_power:
            raise RuntimeError("this Collatz germ cache admits only single transitions")
        found = self._power_engines.get(0)
        if found is not None:
            return found

        def step(
            germ: CollatzAffineSuffixGerm,
        ) -> tuple[CollatzAffineSuffixGerm, tuple[int, int]]:
            advance = self.advance(germ)
            target = self._algebraic_state(advance.target)
            return target, (1, int(advance.valuation))

        out = BinaryLiftEngine(
            step=step,
            key=lambda germ: germ.algebraic_key,
            identity_weight=(0, 0),
            combine_weight=lambda a, b: (int(a[0]) + int(b[0]), int(a[1]) + int(b[1])),
            jump_cache_limit=DIRECT_JUMP_LIMIT,
        )
        self._power_engines[0] = out
        return out

    @staticmethod
    def _admit_event_count(germ: CollatzAffineSuffixGerm, events: int) -> int:
        if not is_runtime_instance(germ, CollatzAffineSuffixGerm):
            raise TypeError(type(germ))
        events = int(events)
        if events < 0:
            raise ValueError(events)
        return events

    def advance_many(
        self,
        germ: CollatzAffineSuffixGerm,
        events: int,
    ) -> CollatzGermPowerAdvance:
        """Jump accelerated Collatz events through the shared binary-lift cache.

        Logical time is deliberately excluded from the semantic key; it is an
        additive action restored on the returned germ.  The valuation sum is
        accumulated as a second additive observer.
        """
        events = self._admit_event_count(germ, events)
        start_steps = int(germ.logical_steps)
        algebraic = self._algebraic_state(germ)
        engine = self._lift_engine()
        target, weight = engine.advance(algebraic, events)
        counted_events, valuation_sum = map(int, weight)
        if counted_events != events:
            raise AssertionError((counted_events, events))
        restored = CollatzAffineSuffixGerm(
            target.multiplier,
            target.offset,
            target.suffix,
            start_steps + events,
        )
        return CollatzGermPowerAdvance(
            restored,
            events,
            valuation_sum,
            engine.metrics(),
        )

    def _event_lift_engine(
        self, arena: object
    ) -> BinaryLiftEngine[CollatzAffineSuffixGerm, CollatzEventNode]:
        """Return the shared lift specialized to one lazy event-monoid arena."""
        if not self._allow_power:
            raise RuntimeError("this Collatz germ cache admits only single transitions")
        if not isinstance(arena, CollatzEventArena):
            raise TypeError(type(arena))
        key = arena.token.serial
        found = self._event_power_engines.get(key)
        if found is not None and found[0]() is arena:
            return found[1]
        owner = ref(self)

        def release_arena(dead: ReferenceType[CollatzEventArena]) -> None:
            cache = owner()
            if cache is not None:
                entry = cache._event_power_engines.get(key)
                if entry is not None and entry[0] is dead:
                    del cache._event_power_engines[key]

        arena_ref = ref(arena, release_arena)

        def live_arena() -> CollatzEventArena:
            live = arena_ref()
            if live is None:
                raise RuntimeError("Collatz event arena has been released")
            return live

        def step(
            germ: CollatzAffineSuffixGerm,
        ) -> tuple[CollatzAffineSuffixGerm, CollatzEventNode]:
            advance = self.advance(germ)
            return self._algebraic_state(advance.target), live_arena().event(
                advance.valuation
            )

        def combine(
            left: CollatzEventNode, right: CollatzEventNode
        ) -> CollatzEventNode:
            return live_arena().concat(left, right)

        engine = BinaryLiftEngine(
            step=step,
            key=lambda germ: germ.algebraic_key,
            identity_weight=arena.identity,
            combine_weight=combine,
            jump_cache_limit=EVENT_JUMP_LIMIT,
        )
        if len(self._event_power_engines) >= EVENT_ENGINE_LIMIT:
            del self._event_power_engines[next(iter(self._event_power_engines))]
        self._event_power_engines[key] = (arena_ref, engine)
        return engine

    def advance_event_power(
        self,
        germ: CollatzAffineSuffixGerm,
        events: int,
        *,
        arena: object,
    ) -> CollatzGermEventPowerAdvance:
        """Jump events and construct their exact lazy event DAG as lift weight."""
        events = self._admit_event_count(germ, events)
        start_steps = int(germ.logical_steps)
        engine = self._event_lift_engine(arena)
        target, root = engine.advance(self._algebraic_state(germ), events)
        effect = getattr(root, "effect", None)
        if effect is None or int(effect.events) != events:
            raise AssertionError((None if effect is None else effect.events, events))
        restored = CollatzAffineSuffixGerm(
            target.multiplier,
            target.offset,
            target.suffix,
            start_steps + events,
        )
        return CollatzGermEventPowerAdvance(restored, events, root, engine.metrics())

    def metrics(self) -> dict[str, int | float]:
        direct = self._power_engines.get(0)
        direct_lift = None if direct is None else direct.metrics()
        event_lifts = [
            engine.metrics() for _arena, engine in self._event_power_engines.values()
        ]
        return {
            "raw_lookups": self.lookups,
            "raw_states": self.raw_state_count,
            "canonical_states": self.canonical_state_count,
            "canonical_hits": self.hits,
            "canonical_misses": self.misses,
            "normalized_quarters": self.normalized_quarters,
            "algebraic_compression_ratio": self.algebraic_compression_ratio,
            "power_jump_hits": 0 if direct_lift is None else direct_lift.jump_hits,
            "event_power_jump_hits": sum(metric.jump_hits for metric in event_lifts),
            "event_power_engines": len(self._event_power_engines),
            "event_power_engine_limit": EVENT_ENGINE_LIMIT,
            "event_power_jump_limit": EVENT_JUMP_LIMIT,
            "power_jump_entries": (
                (0 if direct_lift is None else direct_lift.jump_entries)
                + sum(metric.jump_entries for metric in event_lifts)
            ),
        }


__all__ = [
    "CollatzGermEventPowerAdvance",
    "CollatzGermPowerAdvance",
    "CollatzGermTransitionCache",
]
