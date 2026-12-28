"""Five-reversal source images hosted by the shared TileScheduler."""

from __future__ import annotations

from collections.abc import Callable, Hashable
from dataclasses import dataclass
from enum import StrEnum
from typing import TYPE_CHECKING, Final, cast

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.family_identity import FamilyId
from number_compiler.arithmetic.contracts.scoped_handles import ArenaToken
from number_compiler.hashlife.execution.source_image_inventory import (
    SourceImageBinding,
    SourceImageCandidate,
    SourceImageDemand,
    SourceImageID,
    SourceImageProjection,
    SourceImageView,
)
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import arithmetic_automata as _policy_keys

if TYPE_CHECKING:
    from number_compiler.arithmetic.carry.reflected_h_power import PeriodicPhysicalPlan

    from .open_staircase import FivePaddedFront
    from .padded_train import FiveOrderedStageBand, FivePaddedTrain, FivePaddedWake
    from .staircase_ring import FivePaddedStaircase
    from .term import FiveReverseTerm
    from .translated_run import FiveTranslatedRun
    from .two_ended import FiveEdgeOwner


FIVE_REVERSE_IMAGE_VERSION: Final[str] = "five-reverse-decimal-source-v1"
# Matched source-owner measurements show savings beginning at this horizon.
_MIN_PACKED_STEPS: Final = 64


@dataclass(frozen=True, slots=True, eq=False)
class FiveReverseSource:
    issuer: ArenaToken
    seed: int


@dataclass(frozen=True, slots=True)
class FiveReverseAction:
    steps: int

    def __post_init__(self) -> None:
        if type(self.steps) is not int or self.steps < 0:
            raise ValueError("five-reversal action needs nonnegative physical ticks")


class FiveReverseDemand(StrEnum):
    VALUE = "five-reversal-value"
    PORT = "five-reversal-port"


class FiveReverseSourceAdapter:
    """Family transition rules for scheduler-owned bounded exact images.

    The composite route applies the actual bounded recurrence to the admitted
    source once. It does not claim a logarithmic full-integer powering law.
    """

    family = FamilyId.FIVE_REVERSE.value
    semantic_version = FIVE_REVERSE_IMAGE_VERSION

    def __init__(
        self,
        term: FiveReverseTerm,
        ledger: ResourceLedger,
        source: FiveReverseSource,
        issuer: ArenaToken,
    ) -> None:
        from .term import FiveReverseTerm

        if type(term) is not FiveReverseTerm or type(ledger) is not ResourceLedger:
            raise TypeError("five-reversal adapter needs its exact term and ledger")
        if type(source) is not FiveReverseSource or source.issuer is not issuer:
            raise TypeError("five-reversal adapter source has another issuer")
        self.term = term
        self.ledger = ledger
        self.source = source
        self.issuer = issuer
        self._pointed: tuple[int, int, int] | None = None
        self._edges: FiveEdgeOwner | None = None
        self._translation: FiveTranslatedRun | None = None
        self._translation_checked = False
        self._train: (
            FivePaddedTrain
            | FivePaddedWake
            | FivePaddedFront
            | FivePaddedStaircase
            | None
        ) = None
        self._train_binding: tuple[object, ...] | None = None
        self._train_checked = False

    def validate_source(self, source: object) -> None:
        if (
            type(source) is not FiveReverseSource
            or source is not self.source
            or source.issuer is not self.issuer
            or type(source.seed) is not int
            or source.seed < 0
            or source.seed != self.term.seed
        ):
            raise ValueError("five-reversal source is foreign or malformed")

    def validate_action(self, action: object) -> None:
        if type(action) is not FiveReverseAction:
            raise TypeError("five-reversal action has the wrong type")
        if (
            type(action.steps) is not int
            or not 0 <= action.steps <= self.term.max_steps
        ):
            raise ValueError("five-reversal action exceeds its admitted horizon")

    def pointed_digit(
        self, source: FiveReverseSource, position: int, scratch_owner: int
    ) -> int | None:
        self.term.check_open()
        if (
            self.term.generation != 4
            or self.term.max_state_bits < self.term.seed.bit_length() + 24
        ):
            return None
        self.validate_source(source)
        cached = self._pointed
        if cached is not None and cached[0] == position and cached[2] == scratch_owner:
            self.ledger.check_capacity()
            return cached[1]
        from .pointed_four_tick_digit import pointed_four_tick_digit

        try:
            digit = pointed_four_tick_digit(
                source.seed, position, self.ledger, scratch_owner
            )
        except BlockContextBudgetExceeded:
            return None
        if digit is not None and cached is None:
            # Keep the first admitted coordinate for the life of this source.
            self.ledger.reserve(scratch_owner, entries=1, nodes=3)
            self._pointed = position, digit, scratch_owner
        return digit

    def release_readouts(self, scratch_owner: int) -> None:
        if self._train is not None:
            self.ledger.release(
                scratch_owner, entries=1, nodes=self._train.retained_nodes
            )
            self._train = None
            self._train_binding = None
        if self._translation is not None:
            self.ledger.release(
                scratch_owner, entries=1, nodes=self._translation.retained_nodes
            )
            self._translation = None
        if self._pointed is not None:
            self.ledger.release(self._pointed[2], entries=1, nodes=3)
            self._pointed = None
        if self._edges is not None:
            self._edges.dispose()
            self._edges = None

    def two_ended_transfer(self, steps: int, scratch_owner: int) -> object | None:
        """Use a bounded source-owned endpoint checkpoint when admitted."""
        import os

        if os.environ.get("NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS") != "1":
            return None
        self.term.check_open()
        self.validate_source(self.source)
        if self.term.generation < 32 or self.source.seed.bit_length() < 2048:
            return None
        from .two_ended import FiveEdgeOwner

        if self._edges is None:
            self._edges = FiveEdgeOwner(
                self.source,
                self.ledger,
                self.term.generation,
                self.term.max_steps,
                self.term.max_state_bits,
                scratch_owner,
            )
        return self._edges.transfer(
            self.source,
            self.term.generation,
            steps,
            self.term.max_steps,
            self.term.max_state_bits,
            scratch_owner,
        )

    def read_digit_band(
        self,
        source: FiveReverseSource,
        start: int,
        count: int,
        scratch_owner: int,
        endpoint: Callable[[], int],
    ) -> tuple[int, ...]:
        self.term.check_open()
        self.validate_source(source)
        if not self.term.has_cached_endpoint():
            # The reblocked action needs the preceding cell. The units column
            # remains a valid fringe demand without that inlet.
            if start > 0 and self.term.generation in (2, 4):
                from .indexed_wake import (
                    issue_indexed_wake_pair,
                    issue_reblocked_wake_pair,
                )

                issue = (
                    issue_indexed_wake_pair
                    if self.term.generation == 2
                    else issue_reblocked_wake_pair
                )
                pair = issue(self, source, start, count, scratch_owner)
                if pair is not None:
                    if (
                        pair.source is not source
                        or pair.source_clock != self.term.generation - 2
                        or pair.target_clock != self.term.generation
                        or pair.start != start
                        or len(pair.stages) != count
                    ):
                        raise ValueError("indexed wake source binding changed")
                    if count == 1:
                        self.ledger.bump(_policy_keys.REFLECTED_STRIP_DIGIT_HITS)
                    else:
                        self.ledger.bump(_policy_keys.REFLECTED_STRIP_BAND_HITS)
                        self.ledger.bump(
                            _policy_keys.REFLECTED_STRIP_BAND_DIGITS, count
                        )
                    return tuple(stage.digit for stage in pair.stages)
            train = self._protected_train_band(source, start, count, scratch_owner)
            if train is not None:
                return train
            if not self._translation_checked:
                from .translated_run import issue_five_translated_run

                self._translation = issue_five_translated_run(self, scratch_owner)
                self._translation_checked = True
            translation = self._translation
            if translation is not None:
                if translation.source is not source:
                    raise ValueError(
                        "five-reversal translated strip belongs to another source"
                    )
                band = translation.read(start, count, self.term.generation // 2)
                if band is not None:
                    if count == 1:
                        self.ledger.bump(_policy_keys.REFLECTED_STRIP_DIGIT_HITS)
                    else:
                        self.ledger.bump(_policy_keys.REFLECTED_STRIP_BAND_HITS)
                        self.ledger.bump(
                            _policy_keys.REFLECTED_STRIP_BAND_DIGITS, count
                        )
                    return band
            if count == 1:
                pointed = self.pointed_digit(source, start, scratch_owner)
                if pointed is None and self._edges is not None:
                    pointed = self._edges.initial_digit(
                        source,
                        self.term.generation,
                        self.term.max_steps,
                        self.term.max_state_bits,
                        scratch_owner,
                        start,
                    )
                if pointed is not None:
                    return (pointed,)
            import os

            if (
                os.environ.get("NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS") == "1"
                and source.seed > 0
                and self.term.generation >= 3
                and self.ledger.max_nodes is None
                and self.ledger.max_cache_entries is None
            ):
                width_bound = (source.seed.bit_length() * 30103 + 99999) // 100000 + 1
                if (
                    3322 * (width_bound + self.term.generation + 1) + 999
                ) // 1000 <= self.term.max_state_bits:
                    from number_compiler.arithmetic.carry.padded_h_selected_band import (
                        issued_five_direct_band,
                    )
                    from number_compiler.resources.metric_keys import (
                        five_reverse as keys,
                    )

                    self.term.check_open()
                    self.validate_source(source)
                    issued = issued_five_direct_band(
                        source.seed,
                        self.term.generation,
                        start,
                        count,
                        ledger=self.ledger,
                        scratch_owner=scratch_owner,
                        max_state_bits=self.term.max_state_bits,
                        max_projection_work=None,
                    )
                    self.term.check_open()
                    self.validate_source(source)
                    self.ledger.bump(keys.FIVE_REVERSE_ISSUED_H_BAND_WORK, issued.work)
                    self.ledger.bump(keys.FIVE_REVERSE_ISSUED_H_BAND_HITS)
                    return issued.digits
        value = endpoint()
        for _ in range(start):
            value //= 10
            if value == 0:
                break
        digits: list[int] = []
        for _ in range(count):
            value, digit = divmod(value, 10)
            digits.append(digit)
        return tuple(digits)

    def read_front_hermite(
        self, source: FiveReverseSource, start: int, count: int, scratch_owner: int
    ) -> tuple[int, int] | None:
        """Project a source-issued front or finite wake without an endpoint."""
        self.term.check_open()
        self.validate_source(source)
        try:
            with self.ledger.reservation(
                scratch_owner, entries=4 * count + 16, nodes=64 * count + 256
            ):
                band = self._protected_train_band(
                    source, start, count, scratch_owner, front_only=True
                )
                if band is None:
                    wake = self.cached_wake(source, scratch_owner)
                    if wake is None or self.term.generation % 2:
                        return None
                    ordered = wake.read_stages(
                        start,
                        count,
                        self.term.generation // 2,
                        self.ledger,
                        scratch_owner,
                    )
                    if ordered is None:
                        return None
                    from .padded_edge import five_padded_origin

                    origin = five_padded_origin(self.term.generation // 2)
                    if (
                        ordered.source is not source
                        or ordered.pairs != self.term.generation // 2
                        or ordered.origin != origin
                        or ordered.raw_start != start + origin
                        or len(ordered.stages) != count
                    ):
                        raise ValueError("ordered wake Hermite source or crop changed")
                    band = tuple(stage.digit for stage in ordered.stages)
                    if count == 1:
                        self.ledger.bump(wake.digit_counter)
                    else:
                        self.ledger.bump(wake.band_counter)
                        self.ledger.bump(
                            _policy_keys.REFLECTED_STRIP_BAND_DIGITS, count
                        )
                from number_compiler.arithmetic.polynomials.primary_jet import (
                    primary_jet_pair,
                )

                return primary_jet_pair(band, 16)
        except BlockContextBudgetExceeded:
            return None

    def _checked_train(
        self,
        source: FiveReverseSource,
        scratch_owner: int,
        wake_request: tuple[int, int] | None = None,
    ) -> (
        FivePaddedTrain | FivePaddedWake | FivePaddedFront | FivePaddedStaircase | None
    ):
        if not self._train_checked:
            from .padded_train import issue_five_padded_train

            self._train = issue_five_padded_train(self, scratch_owner, wake_request)
            if self._train is not None:
                self._train_binding = self._train.binding()
            self._train_checked = True
        train = self._train
        if train is None:
            return None
        if train.source is not source:
            raise ValueError("five-reversal train belongs to another source")
        if self._train_binding != train.binding():
            raise ValueError("five-reversal train binding changed")
        return train

    def read_ordered_train_band(
        self, source: FiveReverseSource, start: int, count: int, scratch_owner: int
    ) -> FiveOrderedStageBand | None:
        from .padded_train import FivePaddedTrain, FivePaddedWake

        self.term.check_open()
        self.validate_source(source)
        train = self._checked_train(source, scratch_owner)
        if type(train) not in (FivePaddedTrain, FivePaddedWake):
            return None
        if self.term.generation % 2:
            return None
        issued = cast(FivePaddedTrain | FivePaddedWake, train)
        return issued.read_stages(
            start, count, self.term.generation // 2, self.ledger, scratch_owner
        )

    def cached_wake(
        self, source: FiveReverseSource, scratch_owner: int
    ) -> FivePaddedWake | None:
        """Return only an already-issued, still-bound wake; do not scan a source."""
        from .padded_train import FivePaddedWake

        self.term.check_open()
        self.validate_source(source)
        if not self._train_checked:
            return None
        train = self._checked_train(source, scratch_owner)
        return train if type(train) is FivePaddedWake else None

    def _protected_train_band(
        self,
        source: FiveReverseSource,
        start: int,
        count: int,
        scratch_owner: int,
        *,
        front_only: bool = False,
    ) -> tuple[int, ...] | None:
        train = self._checked_train(
            source, scratch_owner, None if front_only else (start, count)
        )
        if train is None:
            return None
        if front_only:
            from .open_staircase import FivePaddedFront

            if type(train) is not FivePaddedFront:
                return None
        result = train.read(
            start, count, self.term.generation // 2, self.ledger, scratch_owner
        )
        if result is not None:
            if count == 1:
                self.ledger.bump(train.digit_counter)
            else:
                self.ledger.bump(train.band_counter)
                self.ledger.bump(_policy_keys.REFLECTED_STRIP_BAND_DIGITS, count)
        return result

    def validate_payload(self, payload: object) -> None:
        if type(payload) is not int or payload < 0:
            raise TypeError("five-reversal image payload must be a nonnegative integer")
        if payload.bit_length() > self.term.max_state_bits:
            raise ValueError("five-reversal image exceeds the admitted state-bit bound")

    def identity_action(self, source: object) -> FiveReverseAction:
        self.term.check_open()
        self.validate_source(source)
        return FiveReverseAction(0)

    def action_children(
        self, action: object
    ) -> tuple[FiveReverseAction, FiveReverseAction] | None:
        self.validate_action(action)
        exact = cast(FiveReverseAction, action)
        if exact.steps < 2:
            return None
        first = exact.steps // 2
        return FiveReverseAction(first), FiveReverseAction(exact.steps - first)

    def compose_actions(self, before: object, after: object) -> FiveReverseAction:
        self.validate_action(before)
        self.validate_action(after)
        total = (
            cast(FiveReverseAction, before).steps + cast(FiveReverseAction, after).steps
        )
        self.validate_action(FiveReverseAction(total))
        return FiveReverseAction(total)

    def admit_source(self, source: object) -> SourceImageCandidate:
        self.term.check_open()
        self.validate_source(source)
        exact = cast(FiveReverseSource, source)
        return self._candidate(exact.seed, FiveReverseAction(0))

    def apply_primitive(
        self, action: Hashable, source: SourceImageView
    ) -> SourceImageCandidate:
        self.validate_action(action)
        self._validate_view_source(source)
        exact_action = cast(FiveReverseAction, action)
        if exact_action.steps not in (0, 1):
            raise ValueError("five-reversal primitive must be identity or one tick")
        cumulative = self.compose_actions(source.binding.action, exact_action)
        return self._candidate(
            self.apply_steps(cast(int, source.payload), exact_action.steps),
            cumulative,
        )

    def compose_chronological(
        self,
        action: object,
        source: SourceImageView,
        before: SourceImageView,
        after: SourceImageView,
    ) -> SourceImageCandidate:
        self.validate_action(action)
        self._validate_view_source(source)
        self._validate_view_image(before)
        self._validate_view_image(after)
        if before.binding.source is not source.binding.source:
            raise ValueError("five-reversal before image is detached from its source")
        if after.binding.source is not source.binding.source:
            raise ValueError("five-reversal after image is detached from its source")
        children = self.action_children(action)
        if children is None:
            raise ValueError(
                "five-reversal chronological composition needs two children"
            )
        if before.binding.action != self.compose_actions(
            source.binding.action, children[0]
        ):
            raise ValueError("five-reversal before action is detached from its parent")
        if after.binding.action != self.compose_actions(
            before.binding.action, children[1]
        ):
            raise ValueError("five-reversal after action is detached from its parent")
        expected = self.compose_actions(source.binding.action, action)
        if after.binding.action != expected:
            raise ValueError(
                "five-reversal child actions do not compose chronologically"
            )
        return self._candidate(cast(int, after.payload), expected)

    def admitted_input_key(
        self, action: Hashable, source: SourceImageView
    ) -> Hashable | None:
        self.validate_action(action)
        self._validate_view_source(source)
        return source.payload

    def transport_reuse(
        self,
        action: object,
        cached_source: SourceImageView,
        cached_result: SourceImageView,
        source: SourceImageView,
    ) -> SourceImageCandidate:
        self.validate_action(action)
        self._validate_view_image(cached_source)
        self._validate_view_source(source)
        self._validate_view_image(cached_result)
        if cached_source.payload != source.payload:
            raise ValueError("five-reversal relative reuse has another exact source")
        if cached_result.binding.source is not cached_source.binding.source:
            raise ValueError("five-reversal cached result is detached from its source")
        cached_expected = self.compose_actions(cached_source.binding.action, action)
        if cached_result.binding.action != cached_expected:
            raise ValueError("five-reversal relative result has another action")
        receiver_expected = self.compose_actions(source.binding.action, action)
        return self._candidate(cast(int, cached_result.payload), receiver_expected)

    def project(
        self, image: SourceImageView, demand: SourceImageDemand
    ) -> SourceImageProjection:
        self._validate_view_image(image)
        if type(demand) is not SourceImageDemand:
            raise TypeError("five-reversal projection needs a typed demand")
        if demand.parameters:
            raise ValueError("five-reversal projection does not accept parameters")
        try:
            kind = FiveReverseDemand(demand.name)
        except ValueError as error:
            raise ValueError("unknown five-reversal source-image demand") from error
        if kind is FiveReverseDemand.VALUE:
            return SourceImageProjection(image.payload)
        if kind is FiveReverseDemand.PORT:
            return SourceImageProjection(
                self.term.source_port(cast(int, image.payload))
            )
        raise AssertionError("unreachable five-reversal demand")

    def first_failure(self, image: SourceImageView) -> object | None:
        self._validate_view_image(image)
        return None

    def apply_composite(
        self,
        action: Hashable,
        source: SourceImageView,
        demand: SourceImageDemand | None,
    ) -> SourceImageCandidate | None:
        del demand
        self.validate_action(action)
        self._validate_view_source(source)
        exact = cast(FiveReverseAction, action)
        from number_compiler.arithmetic.carry.reflected_h_power import (
            native_periodic_source_plan,
        )

        if (
            source.binding.action == FiveReverseAction(0)
            and source.payload == self.source.seed
        ):
            with native_periodic_source_plan(
                self.source.seed,
                exact.steps,
                5,
                self.term.max_state_bits,
                self.ledger,
                self.term.source_scratch_owner,
                source_identity=self.source,
                max_steps=self.term.max_steps,
            ) as plan:
                if plan is not None:
                    return self.padded_source_candidate(
                        exact, source, native_selected=True, periodic_plan=plan
                    )
        cumulative = self.compose_actions(source.binding.action, exact)
        return self._candidate(
            self.apply_steps(cast(int, source.payload), exact.steps), cumulative
        )

    def apply_steps(self, source: int, steps: int) -> int:
        """Apply a bounded physical action through this live source owner."""
        self.term.check_open()
        self.validate_action(FiveReverseAction(steps))
        self.validate_payload(source)
        from .uniform_band import uniform_band_endpoint

        whole_band = uniform_band_endpoint(self, source, steps)
        if whole_band is not None:
            return whole_band
        if (
            steps >= _MIN_PACKED_STEPS
            and self.ledger.max_nodes is None
            and self.ledger.max_cache_entries is None
        ):
            return self.term.packed_value(source, steps)
        value = source
        for _ in range(steps):
            value = self.term.step_value(value)
        return value

    def padded_source_candidate(
        self,
        action: Hashable,
        source: SourceImageView,
        *,
        native_selected: bool = False,
        periodic_plan: PeriodicPhysicalPlan | None = None,
    ) -> SourceImageCandidate:
        """Compile an explicit candidate from this owner's initial source."""
        self.validate_action(action)
        self._validate_view_source(source)
        if (
            source.binding.action != FiveReverseAction(0)
            or source.payload != self.source.seed
        ):
            raise ValueError("padded action requires its original source image")
        exact = cast(FiveReverseAction, action)
        return self._candidate(
            self.term.padded_source_value(
                exact.steps,
                native_selected=native_selected,
                periodic_plan=periodic_plan,
            ),
            exact,
        )

    def _candidate(self, value: int, action: FiveReverseAction) -> SourceImageCandidate:
        self.validate_payload(value)
        self.validate_action(action)
        port = self.term.source_port(value)
        return SourceImageCandidate(
            payload=value,
            extent=action.steps,
            boundary_ports=(port.high_digits, port.low_digits, port.residue45),
            orientation=1,
            radix=10,
            precision=port.decimal_width,
        )

    def _validate_view_source(self, view: SourceImageView) -> None:
        self._validate_view_image(view)
        if view.binding.source is not self.source:
            raise ValueError("five-reversal source image belongs to another source")

    def _validate_view_image(self, view: SourceImageView) -> None:
        self.term.check_open()
        if (
            type(view) is not SourceImageView
            or type(view.identity) is not SourceImageID
        ):
            raise TypeError(
                "five-reversal operation needs an authenticated scheduler view"
            )
        self.term.require_issued_view(view)
        binding = view.binding
        if type(binding) is not SourceImageBinding or binding.family != self.family:
            raise ValueError("five-reversal source image belongs to another family")
        if binding.semantic_version != self.semantic_version:
            raise ValueError("five-reversal source image has another semantic version")
        self.validate_source(binding.source)
        if type(binding.action) is not FiveReverseAction:
            raise TypeError("five-reversal image has an unknown action identity")
        action = binding.action
        self.validate_action(action)
        self.validate_payload(view.payload)
        payload = cast(int, view.payload)
        port = self.term.source_port(payload)
        if (
            view.failure_prefix is not None
            or binding.extent != action.steps
            or binding.boundary_ports
            != (port.high_digits, port.low_digits, port.residue45)
            or binding.orientation != 1
            or binding.radix != 10
            or binding.precision != port.decimal_width
        ):
            raise ValueError("five-reversal image binding is inconsistent")
