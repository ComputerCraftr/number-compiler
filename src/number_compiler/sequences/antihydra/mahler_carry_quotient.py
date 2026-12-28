"""Source-issued weighted carry actions for centered Antihydra arithmetic.

The physical recurrence is ``H' = floor(3 H / 2)``.  With ``D = H - 1``
the same step is ``D' = (3 D + (D mod 2)) / 2`` and an admitted extent
``n`` therefore has the exact source action

``2**n D_n = 3**n D_0 + J_n``.

This module owns that weighted carry.  It does not issue scheduler successor
authority: every public result remains bound to an already authenticated
Antihydra source image and revalidates that binding before use.  The bounded
eight-tick atoms and their balanced postorder composition are owned by the
shared dyadic scheduler; all additional temporary storage is reserved by the
caller's :class:`RunArithmeticWorkspace`.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from typing import TYPE_CHECKING, Final

from number_compiler.arithmetic.contracts.block_effect import (
    BlockContextBudgetExceeded,
)
from number_compiler.arithmetic.fields.consumer_pullback import (
    ExactRational,
    HalfOpenInterval,
    SaturatingAffineAction,
)
from number_compiler.arithmetic.fields.skew_transfer import SkewTransfer
from number_compiler.hashlife.execution.dyadic_return_records import (
    DyadicReturnActionID,
    DyadicReturnImageID,
    DyadicReturnSourceID,
)
from number_compiler.hashlife.execution.dyadic_return_transport import (
    balanced_residue_effect,
)
from number_compiler.hashlife.execution.source_image_inventory import (
    SourceImageBinding,
    SourceImageID,
    SourceImageView,
)
from number_compiler.resources.metric_keys import antihydra as _keys
from number_compiler.sequences.antihydra.mahler_source_actions import (
    MAX_MAHLER_SOURCE_EXTENT,
    MahlerSourceBoundSafetyAction,
)

if TYPE_CHECKING:
    from number_compiler.sequences.antihydra.arithmetic_images import (
        AntihydraArithmeticImageWorkspace,
    )
    from number_compiler.sequences.antihydra.mahler_x15_source_morphism import (
        X15CarryMorphism,
        X15LaurentCarryInProjection,
    )


MAX_WEIGHTED_CARRY_EXTENT: Final[int] = MAX_MAHLER_SOURCE_EXTENT
_WEIGHTED_CARRY_ISSUANCE_SEAL: Final[object] = object()


def root_guard_from_carry(
    extent: int, innovation: int
) -> tuple[HalfOpenInterval, int | None]:
    """Derive the pinned source-seven fractional guard from its weighted carry."""
    if type(extent) is not int or extent < 0:
        raise ValueError("Mahler guard extent must be a natural integer")
    if type(innovation) is not int or innovation < 0:
        raise ValueError("Mahler guard carry must be a natural integer")
    zero = ExactRational(0)
    if extent == 0:
        if innovation != 0:
            raise ArithmeticError("zero-length source has a carry")
        return HalfOpenInterval(), None
    if extent == 1:
        if innovation != 1:
            raise ArithmeticError("root carry disagrees with source seven")
        return HalfOpenInterval(ExactRational(1, 3), ExactRational(1, 2)), None
    normalized = innovation * (3 if (extent - 2) & 1 else 1) & 3
    if normalized != 1:
        raise ArithmeticError("root carry lost its centered two-bit prefix")
    return HalfOpenInterval(zero, zero), 2


@dataclass(frozen=True, slots=True)
class RootMahlerSafety:
    """Finite safety consequence of an authenticated source transfer."""

    extent: int
    gain: int
    innovation: int
    guard: HalfOpenInterval
    first_failure: int | None
    margin: MahlerSourceBoundSafetyAction

    def action(self) -> SaturatingAffineAction:
        denominator = 1 << (self.extent + 2)
        cap = self.margin.cap_hat
        return SaturatingAffineAction(
            ExactRational(self.gain, 1 << self.extent),
            ExactRational(self.margin.offset_hat, denominator),
            None if cap is None else ExactRational(cap, denominator),
        )

    def matches(self, action: object) -> bool:
        """Compare a cached action with the issued integer coefficients."""
        if type(action) is not SaturatingAffineAction:
            return False
        denominator = 1 << (self.extent + 2)
        scale, offset, cap = action.scale, action.offset, action.cap
        expected_cap = self.margin.cap_hat
        return (
            scale.numerator * (1 << self.extent) == self.gain * scale.denominator
            and offset.numerator * denominator
            == self.margin.offset_hat * offset.denominator
            and (
                cap is None
                if expected_cap is None
                else cap is not None
                and cap.numerator * denominator == expected_cap * cap.denominator
            )
        )


def root_safety_from_authenticated_image(
    workspace: object, endpoint_h: int
) -> RootMahlerSafety:
    """Consume the root after its source owner has authenticated the image."""
    from number_compiler.sequences.antihydra.arithmetic_images import (
        ANTIHYDRA_ARITHMETIC_LAW,
        AntihydraArithmeticImageWorkspace,
    )

    if (
        type(workspace) is not AntihydraArithmeticImageWorkspace
        or type(endpoint_h) is not int
        or endpoint_h < 1
        or workspace.seed != 8
        or workspace.law != ANTIHYDRA_ARITHMETIC_LAW
    ):
        raise ValueError("Mahler safety needs its authenticated source")
    summary = workspace.image_node(workspace.root_payload).summary
    transfer = summary.transfer
    extent = workspace.returns
    denominator = 1 << extent
    if (
        type(transfer) is not SkewTransfer
        or summary.width != extent
        or transfer.lower != denominator
    ):
        raise ValueError("Mahler safety lost its authenticated transfer")
    gain = transfer.upper
    innovation = gain + transfer.offset - denominator
    if (
        not 0 <= innovation <= gain - denominator
        or gain * 7 + innovation != denominator * (endpoint_h - 1)
    ):
        raise ValueError("Mahler safety lost its centered source congruence")
    guard, failure = root_guard_from_carry(extent, innovation)
    if extent:
        cap = 6 if extent == 1 else 6 * gain - 12 * innovation
        if extent >= 2 and cap >= 0:
            raise ArithmeticError("Mahler guard and negative cap disagree")
        margin = MahlerSourceBoundSafetyAction(extent, -12 * innovation, cap)
    else:
        margin = MahlerSourceBoundSafetyAction()
    return RootMahlerSafety(extent, gain, innovation, guard, failure, margin)


_METRICS: Final[tuple[str, ...]] = (
    _keys.ANTIHYDRA_WEIGHTED_CARRY_REQUESTS,
    _keys.ANTIHYDRA_WEIGHTED_CARRY_BLOCK_REQUESTS,
    _keys.ANTIHYDRA_WEIGHTED_CARRY_BLOCK_HITS,
    _keys.ANTIHYDRA_WEIGHTED_CARRY_BLOCK_MISSES,
    _keys.ANTIHYDRA_WEIGHTED_CARRY_LEAF_STEPS,
    _keys.ANTIHYDRA_WEIGHTED_CARRY_COMPOSITIONS,
    _keys.ANTIHYDRA_WEIGHTED_CARRY_OPERAND_BITS,
    _keys.ANTIHYDRA_WEIGHTED_CARRY_TROPICAL_COMPOSITIONS,
    _keys.ANTIHYDRA_WEIGHTED_CARRY_PROJECTION_REQUESTS,
    _keys.ANTIHYDRA_WEIGHTED_CARRY_PROJECTION_OPERAND_BITS,
)


@dataclass(frozen=True, slots=True)
class _CarryIssuanceCertificate:
    issuer: object
    payload: tuple[object, ...]


@dataclass(frozen=True, slots=True, init=False)
class IssuedWeightedCarry:
    """An exact weighted carry still owned by its source-image occurrence."""

    width: int
    residue: int
    innovation: int
    delta: int
    minimum: int
    odd_h_steps: int
    gain: int
    denominator: int
    skew: SkewTransfer[int]
    cap_hat: int | None
    forced_mod4: bool | None
    first_centered_bit: int | None
    last_centered_bit: int | None
    _workspace: AntihydraArithmeticImageWorkspace
    _source_image: SourceImageID
    _source: DyadicReturnSourceID
    _action: DyadicReturnActionID
    _binding: SourceImageBinding
    _centered_source: int
    _projection_payload: DyadicReturnImageID | None
    _issuer: object
    _certificate: _CarryIssuanceCertificate
    _snapshot: tuple[object, ...]

    @property
    def centered_source(self) -> int:
        self.require_issued()
        return self._centered_source

    @property
    def physical_transfer(self) -> SkewTransfer[int]:
        """The exact H transfer consumed by the production image publisher."""
        self.require_issued()
        return SkewTransfer(
            self.gain,
            self.innovation + self.denominator - self.gain,
            self.denominator,
        )

    def charge_projection_metric(self, name: str, amount: int = 1) -> None:
        """Charge a demanded child projection to this source owner."""
        self.charge_projection_metrics(((name, amount),))

    def charge_projection_metrics(self, entries: tuple[tuple[str, int], ...]) -> None:
        """Validate once, then charge a bounded projection work batch."""
        self.require_issued()
        if type(entries) is not tuple:
            raise TypeError("projection metrics must be an immutable batch")
        for name, amount in entries:
            if (
                type(name) is not str
                or not name
                or type(amount) is not int
                or amount < 0
            ):
                raise ValueError("projection metric batch has an invalid entry")
            self._workspace.ledger.bump(name, amount)

    def has_same_resource_owner(self, other: IssuedWeightedCarry) -> bool:
        self.require_issued()
        if type(other) is not IssuedWeightedCarry:
            return False
        other.require_issued()
        return self._workspace.ledger is other._workspace.ledger

    def require_issued(self) -> None:
        """Reject stale, foreign, or mutated carry/source publications."""
        from number_compiler.sequences.antihydra.arithmetic_images import (
            ANTIHYDRA_ARITHMETIC_LAW,
            AntihydraArithmeticImageWorkspace,
        )

        workspace = self._workspace
        certificate = getattr(self, "_certificate", None)
        if (
            getattr(self, "_issuer", None) is not _WEIGHTED_CARRY_ISSUANCE_SEAL
            or type(certificate) is not _CarryIssuanceCertificate
            or certificate.issuer is not _WEIGHTED_CARRY_ISSUANCE_SEAL
            or certificate.payload != self.publication_payload()
        ):
            raise ValueError("weighted carry was not issued by its source owner")
        if type(workspace) is not AntihydraArithmeticImageWorkspace:
            raise TypeError("weighted carry has another workspace type")
        workspace.validate_law()
        if workspace.law != ANTIHYDRA_ARITHMETIC_LAW:
            raise ValueError("weighted carry has another arithmetic law")
        workspace.validate_source(self._source)
        workspace.validate_action(self._action)
        view = workspace.scheduler.source_image_view(workspace, self._source_image)
        admitted = workspace.source_node(self._source)
        expected_binding_action = (
            self._action if self._projection_payload is not None else workspace.identity
        )
        source_h = self._centered_source + 1
        if (
            view.binding != self._binding
            or view.binding.source != self._source
            or view.binding.action != expected_binding_action
            or view.failure_prefix is not None
            or not admitted.exact
            or admitted.precision != self.width
            or workspace.action_node(self._action).width != self.width
            or admitted.residue != _low_bits(source_h, admitted.precision)
            or admitted.lift != source_h >> admitted.precision
            or self._centered_source < 0
            or self.residue != _low_bits(self._centered_source, self.width)
        ):
            raise ValueError("weighted carry lost its exact source/action binding")
        projection = self._projection_payload
        if projection is not None:
            workspace.validate_payload(projection)
            image = workspace.image_node(projection)
            if (
                view.payload != projection
                or image.source != self._source
                or image.action != self._action
                or image.summary.width != self.width
                or image.summary.transfer.upper != self.gain
                or image.summary.transfer.lower != self.denominator
                or image.summary.transfer.offset
                != self.innovation + self.denominator - self.gain
                or image.summary.delta != self.delta
                or image.summary.minimum != self.minimum
                or image.summary.odd_steps != self.odd_h_steps
            ):
                raise ValueError("weighted carry projection lost its root image")
            if (
                self.cap_hat is not None
                or self.forced_mod4 is not None
                or self.first_centered_bit is not None
                or self.last_centered_bit is not None
            ):
                raise ValueError("weighted carry projection forged unknown metadata")
        elif (
            self.cap_hat is not None
            or self.forced_mod4 is not None
            or self.first_centered_bit is not None
            or self.last_centered_bit is not None
        ):
            raise ValueError("weighted carry producer forged unissued metadata")
        if self.publication_payload() != self._snapshot:
            raise ValueError("weighted carry publication was altered")

    def bound_endpoints(self) -> tuple[int, int]:
        return self._centered_source, self.endpoint(self._centered_source)

    def endpoint(self, centered_source: int) -> int:
        """Apply this carry only to a source in its admitted dyadic inlet."""
        self.require_issued()
        if type(centered_source) is not int or centered_source < 0:
            raise ValueError("centered source must be nonnegative")
        if _low_bits(centered_source, self.width) != self.residue:
            raise ValueError("weighted carry has another dyadic source guard")
        numerator = self.gain * centered_source + self.innovation
        if numerator & (self.denominator - 1):
            raise ArithmeticError("weighted carry lost exact integrality")
        return numerator >> self.width

    def centered_state_at(
        self, ticks: int, *, reserve_bits: Callable[[int], None]
    ) -> int:
        """Project one physical state from the issued horizon's innovation.

        The fractional tail starting at J / 3**width has terminal tail zero.
        Backward substitution through the admitted parity word keeps each
        earlier tail in [0, 1), so its integer part recovers the physical state.
        """
        self.require_issued()
        if type(ticks) is not int or not 0 <= ticks <= self.width:
            raise ValueError("physical tick is outside the issued carry extent")
        source = self._centered_source
        if ticks == 0:
            return source
        # Bound the powers, quotient, product, and numerator before allocating
        # them. The caller owns scratch for the operation and its result.
        bits = 6 * (self.gain.bit_length() + source.bit_length() + 1)
        reserve_bits(bits)
        prefix_gain: int
        suffix_gain: int
        if ticks <= self.width - ticks:
            prefix_gain = _weighted_gain(ticks)
            suffix_gain = self.gain // prefix_gain
        else:
            suffix_gain = _weighted_gain(self.width - ticks)
            prefix_gain = self.gain // suffix_gain
        return (prefix_gain * source + self.innovation // suffix_gain) >> ticks

    def x15_morphism(self, *, reserve_bits: Callable[[int], None]) -> X15CarryMorphism:
        """Demand the multiplicative source morphism without another replay."""
        from number_compiler.sequences.antihydra.mahler_x15_source_morphism import (
            X15CarryMorphism,
        )

        return X15CarryMorphism.from_carry(self, reserve_bits=reserve_bits)

    def next_laurent_carry_projection(
        self,
        places: int,
        *,
        reserve_bits: Callable[[int], None],
    ) -> X15LaurentCarryInProjection:
        """Snapshot the one-step decimal carry from the issued endpoint."""
        self.require_issued()
        if type(places) is not int or not 1 <= places <= 4096:
            raise ValueError("Laurent projection width must be in 1..4096")
        if not callable(reserve_bits):
            raise TypeError("Laurent projection requires a scratch reservation")
        reserve_bits(
            24 * (self.width + self._centered_source.bit_length() + places + 64)
        )
        target = self.endpoint(self._centered_source) + 1
        from number_compiler.sequences.antihydra.mahler_x15_source_morphism import (
            X15LaurentCarryInProjection,
        )

        return X15LaurentCarryInProjection.from_target(target, places)

    def demanded_next_parity_xor(self, *, reserve_bits: Callable[[int], None]) -> int:
        """Read next physical parity directly from the issued endpoint."""
        self.require_issued()
        if not callable(reserve_bits):
            raise TypeError("next parity requires a scratch reservation")
        reserve_bits(24 * (self.width + self._centered_source.bit_length() + 64))
        current = self.endpoint(self._centered_source) + 1
        return ((3 * current - (current & 1)) // 2) & 1

    def demanded_weighted_next_depth_classes(
        self, *, reserve_bits: Callable[[int], None]
    ) -> tuple[WeightedCarryClass, WeightedCarryClass]:
        """Lift one authenticated parent into both exact semantic children.

        The returned values are guarded arithmetic classes, not issued source
        handles.  A future physical action still needs its scheduler/source
        publication.  Computing the pair uses one parent correction and the
        two possible next parity bits; it never replays two carry words.
        """
        self.require_issued()
        if self.width >= MAX_WEIGHTED_CARRY_EXTENT:
            raise BlockContextBudgetExceeded(
                "weighted future lift exceeds source budget"
            )
        if not callable(reserve_bits):
            raise TypeError("weighted future lift requires scratch reservation")
        reserve_bits(24 * (self.width + self._centered_source.bit_length() + 64))
        children, _parent_endpoint = self._weighted_next_depth_classes()
        return children

    def _weighted_next_depth_classes(
        self,
    ) -> tuple[tuple[WeightedCarryClass, WeightedCarryClass], int]:
        """Internal lift after the caller has authenticated and reserved."""
        parent = _weighted_class_from_admitted(self)
        children = parent.lift_children()
        parent_endpoint = parent.endpoint(self._centered_source)
        selected = children[(self._centered_source >> self.width) & 1]
        current = parent_endpoint + 1
        expected = (3 * current - (current & 1)) // 2 - 1
        if selected.endpoint(self._centered_source) != expected:
            raise ArithmeticError("weighted child does not match its issued source")
        return children, parent_endpoint

    def publication_payload(self) -> tuple[object, ...]:
        """Return the immutable semantic value authenticated at publication."""
        return (
            self.width,
            self.residue,
            self.innovation,
            self.delta,
            self.minimum,
            self.odd_h_steps,
            self.gain,
            self.denominator,
            self.skew,
            self.cap_hat,
            self.forced_mod4,
            self.first_centered_bit,
            self.last_centered_bit,
            self._source_image,
            self._source,
            self._action,
            self._binding,
            self._centered_source,
            self._projection_payload,
            self._issuer,
        )


@dataclass(frozen=True, slots=True)
class WeightedCarryClass:
    """Source-free finite physical carry action on one dyadic cylinder.

    This is a semantic finite-horizon class, not source or issuance authority.
    ``correction`` is the physical K in
    ``2**width * H' = 3**width * H - K``.  The source owner must issue a
    corresponding action before a class can be used as a production handle.
    """

    width: int
    residue: int
    correction: int
    delta: int
    minimum: int
    odd_h_steps: int
    first_centered_bit: int | None
    last_centered_bit: int | None

    def __post_init__(self) -> None:
        integers = (
            self.width,
            self.residue,
            self.correction,
            self.delta,
            self.minimum,
            self.odd_h_steps,
        )
        if (
            any(type(value) is not int for value in integers)
            or self.width < 0
            or self.width > MAX_WEIGHTED_CARRY_EXTENT
        ):
            raise ValueError("weighted carry class needs exact integer fields")
        denominator = 1 << self.width
        gain = 3**self.width
        if (
            not 0 <= self.residue < denominator
            or not 0 <= self.correction <= gain - denominator
            or not 0 <= self.odd_h_steps <= self.width
            or self.delta != 2 * self.width - 3 * self.odd_h_steps
            or not -self.width <= self.minimum <= min(0, self.delta)
            or any(
                value is not None and type(value) is not int
                for value in (self.first_centered_bit, self.last_centered_bit)
            )
            or self.first_centered_bit not in (0, 1, None)
            or self.last_centered_bit not in (0, 1, None)
            or (
                self.width == 0
                and (
                    self.first_centered_bit is not None
                    or self.last_centered_bit is not None
                )
            )
            or (self.width > 0 and self.first_centered_bit != (self.residue & 1))
        ):
            raise ValueError("weighted carry class has an invalid cylinder or ledger")
        numerator = gain * (self.residue + 1) - self.correction
        if numerator < denominator or numerator % denominator:
            raise ValueError("weighted carry class is not exact on its cylinder")
        expected_last = _weighted_last_centered_bit(self.correction, self.width)
        if self.last_centered_bit != expected_last:
            raise ValueError("weighted carry class has an invalid final bit")

    @classmethod
    def from_issued(cls, carry: IssuedWeightedCarry) -> WeightedCarryClass:
        """Project a validated source-owned action into a semantic class."""
        if type(carry) is not IssuedWeightedCarry:
            raise TypeError("weighted class projection requires an issued carry")
        carry.require_issued()
        return _weighted_class_from_admitted(carry)

    @property
    def gain(self) -> int:
        return _weighted_gain(self.width)

    @property
    def denominator(self) -> int:
        return 1 << self.width

    @property
    def innovation(self) -> int:
        """Centered affine offset corresponding to the physical correction."""
        return self.gain - self.denominator - self.correction

    def _endpoint_unchecked(self, centered_source: int) -> int:
        gain = _weighted_gain(self.width)
        denominator = 1 << self.width
        numerator = gain * (centered_source + 1) - self.correction
        if numerator % denominator:
            raise ValueError("weighted carry class is not integral on its cylinder")
        return numerator // denominator - 1

    def endpoint(self, centered_source: int) -> int:
        """Apply the finite action only inside its complete dyadic cylinder."""
        if type(centered_source) is not int or centered_source < 0:
            raise ValueError("centered source must be a nonnegative exact integer")
        if centered_source % self.denominator != self.residue:
            raise ValueError("weighted carry class has another dyadic source guard")
        return self._endpoint_unchecked(centered_source)

    def lift_children(
        self,
    ) -> tuple[WeightedCarryClass, WeightedCarryClass]:
        """Use one parent K and complementary next parities for both children."""
        if self.width >= MAX_WEIGHTED_CARRY_EXTENT:
            raise BlockContextBudgetExceeded(
                "weighted future lift exceeds source budget"
            )
        centered_endpoint = self.endpoint(self.residue)
        centered_bit = centered_endpoint & 1
        next_width = self.width + 1
        source_lift = 1 << self.width
        base = 3 * self.correction
        low_correction = base + source_lift * (1 - centered_bit)
        high_correction = base + source_lift * centered_bit

        def child(
            residue: int, correction: int, bit: int, *, odd_increment: int
        ) -> WeightedCarryClass:
            return WeightedCarryClass(
                next_width,
                residue,
                correction,
                self.delta + 3 * bit - 1,
                min(self.minimum, self.delta + 3 * bit - 1),
                self.odd_h_steps + odd_increment,
                self.first_centered_bit if self.width else bit,
                bit,
            )

        return (
            child(
                self.residue,
                low_correction,
                centered_bit,
                odd_increment=1 - centered_bit,
            ),
            child(
                self.residue + source_lift,
                high_correction,
                1 - centered_bit,
                odd_increment=centered_bit,
            ),
        )


def _weighted_last_centered_bit(correction: int, width: int) -> int | None:
    """Recover the last consumed source bit from the exact physical K."""
    if width == 0:
        return None
    # K_m = 3 K_(m-1) + 2^(m-1) * (H_(m-1) mod 2).  Since 2^(m-1)
    # is a unit modulo three, K_m identifies that final physical inlet bit
    # without replaying the preceding carry tape.
    physical_bit = (correction % 3) * pow(2, width - 1, 3) % 3
    if physical_bit not in (0, 1):
        raise ValueError("weighted correction has no final physical parity bit")
    return 1 - physical_bit


def _weighted_gain(width: int) -> int:
    """Return the admitted exact gain, normalizing the builtin pow type."""
    if type(width) is not int or not 0 <= width <= MAX_WEIGHTED_CARRY_EXTENT:
        raise ValueError("weighted carry width is outside its admitted range")
    # `pow` computes an exact integer here; the explicit conversion keeps
    # static analyzers from propagating Any from the builtin power overload.
    return int(pow(3, width))


def _weighted_class_from_admitted(carry: IssuedWeightedCarry) -> WeightedCarryClass:
    """Project an already source-authenticated carry into its semantic class."""
    correction = carry.gain - carry.denominator - carry.innovation
    first = None if carry.width == 0 else carry.residue & 1
    last = _weighted_last_centered_bit(correction, carry.width)
    return WeightedCarryClass(
        carry.width,
        carry.residue,
        correction,
        carry.delta,
        carry.minimum,
        carry.odd_h_steps,
        first,
        last,
    )


@dataclass(frozen=True, slots=True)
class _CarryEffect:
    skew: SkewTransfer[int]
    delta: int
    minimum: int
    odd_h_steps: int
    cap_hat: int | None
    forced_mod4: bool | None
    first_centered_bit: int | None
    last_centered_bit: int | None


def issued_weighted_carry(
    workspace: AntihydraArithmeticImageWorkspace,
    source: SourceImageView,
    action: DyadicReturnActionID,
    *,
    reserve_bits: Callable[[int], None],
) -> IssuedWeightedCarry:
    """Construct the cold exact carry before the root image is published."""
    from number_compiler.sequences.antihydra.arithmetic_images import (
        ANTIHYDRA_ARITHMETIC_LAW,
        AntihydraArithmeticImageWorkspace,
    )

    if type(workspace) is not AntihydraArithmeticImageWorkspace:
        raise TypeError("weighted carry requires an Antihydra workspace")
    if type(source) is not SourceImageView:
        raise TypeError("weighted carry requires an authenticated source view")
    if type(action) is not DyadicReturnActionID:
        raise TypeError("weighted carry requires a dyadic action")
    if not callable(reserve_bits):
        raise TypeError("weighted carry requires a scratch reservation hook")
    _declare_metrics(workspace)
    workspace.ledger.bump(_keys.ANTIHYDRA_WEIGHTED_CARRY_REQUESTS)
    workspace.validate_action(action)
    workspace.validate_payload(source.payload)
    if workspace.scheduler.source_image_view(workspace, source.identity) != source:
        raise ValueError("weighted carry source view was not issued by this scheduler")
    if workspace.law != ANTIHYDRA_ARITHMETIC_LAW:
        raise ValueError("weighted carry has another arithmetic law")
    source_id = source.binding.source
    if type(source_id) is not DyadicReturnSourceID:
        raise TypeError("weighted carry source has another sort")
    admitted = workspace.source_node(source_id)
    width = workspace.action_node(action).width
    if (
        source.binding.action != workspace.identity
        or source.failure_prefix is not None
        or not admitted.exact
        or admitted.precision != width
        or width <= 0
    ):
        raise ValueError("weighted carry requires an exact identity source")
    if width > MAX_WEIGHTED_CARRY_EXTENT:
        raise BlockContextBudgetExceeded("weighted carry extent exceeds hard limit")
    # Reserve for any explicit non-root source lift, balanced worklist fields,
    # and result before materializing wide arithmetic.
    source_bound = max(1, admitted.residue.bit_length(), admitted.lift.bit_length())
    reserve_bits(16_384 + 16 * (width + source_bound + 64))
    source_h = _issued_physical_source(workspace, source_id, action, admitted)
    if source_h <= 0:
        raise ValueError("weighted carry requires a positive physical source")
    centered_source = source_h - 1
    effect = _power(
        workspace,
        centered_source,
        width,
        reserve_bits=reserve_bits,
    )
    return _issue(
        workspace,
        source,
        source_id,
        action,
        centered_source,
        effect,
        projection_payload=None,
    )


def project_weighted_carry(
    workspace: AntihydraArithmeticImageWorkspace,
    *,
    reserve_bits: Callable[[int], None],
) -> IssuedWeightedCarry:
    """Project ``J`` from the authenticated root transfer without parity replay."""
    from number_compiler.sequences.antihydra.arithmetic_images import (
        AntihydraArithmeticImageWorkspace,
    )

    if type(workspace) is not AntihydraArithmeticImageWorkspace:
        raise TypeError("weighted carry projection requires Antihydra")
    if not callable(reserve_bits):
        raise TypeError("weighted carry projection requires scratch reservation")
    _declare_metrics(workspace)
    workspace.ledger.bump(_keys.ANTIHYDRA_WEIGHTED_CARRY_PROJECTION_REQUESTS)
    workspace.validate()
    source = workspace.source_node(workspace.root_source)
    summary = workspace.summary()
    width = summary.width
    if width > MAX_WEIGHTED_CARRY_EXTENT:
        raise BlockContextBudgetExceeded("weighted carry extent exceeds hard limit")
    bits = 8 * (
        width
        + max(1, source.residue.bit_length(), source.lift.bit_length())
        + max(1, abs(summary.transfer.offset).bit_length())
        + 64
    )
    reserve_bits(bits)
    workspace.ledger.bump(_keys.ANTIHYDRA_WEIGHTED_CARRY_PROJECTION_OPERAND_BITS, bits)
    centered_source = workspace.seed - 1
    gain = summary.transfer.upper
    denominator = summary.transfer.lower
    innovation = summary.transfer.offset + gain - denominator
    skew = SkewTransfer(gain, innovation, denominator)
    centered_bit_sum = width - summary.odd_steps
    if summary.delta != 3 * centered_bit_sum - width:
        raise ValueError("root ledger is inconsistent with its weighted carry")
    effect = _CarryEffect(
        skew,
        summary.delta,
        summary.minimum,
        summary.odd_steps,
        None,
        None,
        None,
        None,
    )
    view = workspace.scheduler.source_image_view(workspace, workspace.root_image)
    carry = _issue(
        workspace,
        view,
        workspace.root_source,
        workspace.root_action,
        centered_source,
        effect,
        projection_payload=workspace.root_payload,
    )
    if carry.endpoint(centered_source) != workspace.endpoint() - 1:
        raise ArithmeticError("root weighted carry disagrees with physical endpoint")
    return carry


def _issue(
    workspace: AntihydraArithmeticImageWorkspace,
    source: SourceImageView,
    source_id: DyadicReturnSourceID,
    action: DyadicReturnActionID,
    centered_source: int,
    effect: _CarryEffect,
    *,
    projection_payload: DyadicReturnImageID | None,
) -> IssuedWeightedCarry:
    value = object.__new__(IssuedWeightedCarry)
    fields: tuple[tuple[str, object], ...] = (
        ("width", workspace.action_node(action).width),
        ("residue", _low_bits(centered_source, workspace.action_node(action).width)),
        ("innovation", effect.skew.offset),
        ("delta", effect.delta),
        ("minimum", effect.minimum),
        ("odd_h_steps", effect.odd_h_steps),
        ("gain", effect.skew.upper),
        ("denominator", effect.skew.lower),
        ("skew", effect.skew),
        ("cap_hat", effect.cap_hat),
        ("forced_mod4", effect.forced_mod4),
        ("first_centered_bit", effect.first_centered_bit),
        ("last_centered_bit", effect.last_centered_bit),
        ("_workspace", workspace),
        ("_source_image", source.identity),
        ("_source", source_id),
        ("_action", action),
        ("_binding", source.binding),
        ("_centered_source", centered_source),
        ("_projection_payload", projection_payload),
        ("_issuer", _WEIGHTED_CARRY_ISSUANCE_SEAL),
    )
    for name, item in fields:
        object.__setattr__(value, name, item)
    snapshot = value.publication_payload()
    object.__setattr__(
        value,
        "_certificate",
        _CarryIssuanceCertificate(_WEIGHTED_CARRY_ISSUANCE_SEAL, snapshot),
    )
    object.__setattr__(value, "_snapshot", snapshot)
    value.require_issued()
    return value


def _power(
    workspace: AntihydraArithmeticImageWorkspace,
    centered_source: int,
    width: int,
    *,
    reserve_bits: Callable[[int], None],
) -> _CarryEffect:
    source_h = centered_source + 1
    source_residue = _low_bits(source_h, width)
    reserve_bits(
        16_384 + 16 * (width + source_h.bit_length() + source_residue.bit_length() + 64)
    )
    counters = workspace.ledger.counters
    prefix = workspace.counter_prefix

    def count(suffix: str) -> int:
        return counters.get(f"{prefix}_{suffix}", 0)

    before_lookups = count("finite_block_lookups")
    before_hits = count("finite_block_hits")
    before_misses = count("finite_block_misses")
    before_steps = count("transient_leaf_steps")
    before_finite_compositions = count("finite_block_compositions")
    before_balanced_compositions = count("balanced_effect_compositions")
    try:
        physical = balanced_residue_effect(
            workspace,
            width,
            source_residue,
            retain_cache=False,
        )
    finally:
        workspace.ledger.bump(
            _keys.ANTIHYDRA_WEIGHTED_CARRY_BLOCK_REQUESTS,
            count("finite_block_lookups") - before_lookups,
        )
        workspace.ledger.bump(
            _keys.ANTIHYDRA_WEIGHTED_CARRY_BLOCK_HITS,
            count("finite_block_hits") - before_hits,
        )
        workspace.ledger.bump(
            _keys.ANTIHYDRA_WEIGHTED_CARRY_BLOCK_MISSES,
            count("finite_block_misses") - before_misses,
        )
        workspace.ledger.bump(
            _keys.ANTIHYDRA_WEIGHTED_CARRY_LEAF_STEPS,
            count("transient_leaf_steps") - before_steps,
        )
        workspace.ledger.bump(
            _keys.ANTIHYDRA_WEIGHTED_CARRY_COMPOSITIONS,
            count("finite_block_compositions")
            - before_finite_compositions
            + count("balanced_effect_compositions")
            - before_balanced_compositions,
        )
    transfer = physical.transfer
    centered = SkewTransfer(
        transfer.upper,
        transfer.offset + transfer.upper - transfer.lower,
        transfer.lower,
    )
    workspace.ledger.bump(
        _keys.ANTIHYDRA_WEIGHTED_CARRY_OPERAND_BITS,
        sum(
            max(1, abs(value).bit_length())
            for value in (
                source_h,
                source_residue,
                transfer.upper,
                transfer.offset,
                transfer.lower,
                centered.offset,
                physical.delta,
                physical.minimum,
                physical.odd_steps,
            )
        )
        + width.bit_length(),
    )
    return _CarryEffect(
        centered,
        physical.delta,
        physical.minimum,
        physical.odd_steps,
        None,
        None,
        None,
        None,
    )


def _declare_metrics(workspace: AntihydraArithmeticImageWorkspace) -> None:
    for name in _METRICS:
        workspace.ledger.bump(name, 0)


def _low_bits(value: int, width: int) -> int:
    if width == 0 or value == 0:
        return 0
    if value.bit_length() <= width:
        return value
    return value & ((1 << width) - 1)


def _issued_physical_source(
    workspace: AntihydraArithmeticImageWorkspace,
    source_id: DyadicReturnSourceID,
    action: DyadicReturnActionID,
    admitted: object,
) -> int:
    """Read the authenticated root seed without rebuilding an intermediate."""
    from number_compiler.hashlife.execution.dyadic_return_records import (
        DyadicReturnSourceRecord,
    )

    if type(admitted) is not DyadicReturnSourceRecord:
        raise TypeError("weighted carry source has another record type")
    if source_id == workspace.root_source and action == workspace.root_action:
        source_h = workspace.seed
        if (
            admitted.residue != _low_bits(source_h, admitted.precision)
            or admitted.lift != source_h >> admitted.precision
        ):
            raise ValueError("weighted carry root disagrees with its issued seed")
        return source_h
    # Explicit non-root research sources have no independent endpoint owner;
    # their exact, authenticated source record is the authority.
    if admitted.lift == 0:
        return admitted.residue
    return admitted.residue + (admitted.lift << admitted.precision)


__all__ = [
    "IssuedWeightedCarry",
    "MAX_WEIGHTED_CARRY_EXTENT",
    "WeightedCarryClass",
    "issued_weighted_carry",
    "project_weighted_carry",
]
