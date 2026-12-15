"""Authenticated multiplication-by-15 view of an Antihydra weighted carry.

For ``H = D + 1`` the centered carry supplies ``J`` and the physical floor
correction is ``K = 3**n - 2**n - J``.  The raw and physical decimal lifts
are deliberately kept distinct::

    15**n H                         (raw multiplication)
    15**n H - 5**n K = 10**n H_n   (iterated physical floors)

Large decimal powers are materialized only by explicit demand methods after
the caller has reserved scratch space.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from operator import add, mul
from typing import TYPE_CHECKING

from number_compiler.arithmetic.fields.dyadic_unit_phase import (
    DyadicBorrowCut,
    DyadicBorrowFrontier,
    DyadicCarryCut,
    DyadicCarryFrontier,
    DyadicUnitPhase,
)
from number_compiler.arithmetic.fields.dyadic_unit_phase import (
    dyadic_borrow_frontier as compute_dyadic_borrow_frontier,
)
from number_compiler.arithmetic.fields.skew_transfer import SkewTransfer

_X15_MORPHISM_ISSUANCE_SEAL = object()

if TYPE_CHECKING:
    from number_compiler.sequences.antihydra.mahler_carry_quotient import (
        IssuedWeightedCarry,
    )
    from number_compiler.sequences.antihydra.mahler_diagonal_carry import (
        DiagonalCarryTower,
    )

    from .runtime import ArithmeticResult


@dataclass(frozen=True, slots=True)
class X15IntegerCut:
    """Raw dyadic quotient/remainder paired with the physical endpoint."""

    raw_quotient: int
    raw_remainder: int
    denominator: int
    physical_endpoint: int
    floor_correction: int


@dataclass(frozen=True, slots=True)
class X15ScaledIntegerPair:
    raw_numerator: int
    floor_numerator: int
    physical_numerator: int


@dataclass(frozen=True, slots=True)
class TwoParentX15Floor:
    future: int
    remainder_correction: int


@dataclass(frozen=True, slots=True)
class PhysicalBorrowSpan:
    """Binary cuts with the authenticated prefix minimum, without a clock claim."""

    frontier: DyadicBorrowFrontier
    endpoint: int
    balance: int
    minimum: int
    raw_carries: DyadicCarryFrontier | None
    correction_carries: DyadicCarryFrontier | None


def _span_ports(
    phase: DyadicUnitPhase,
    source: int,
    cuts: tuple[DyadicBorrowCut, ...],
    width: int,
    *,
    correction: bool,
) -> DyadicCarryFrontier:
    # At j the observed product chunk includes the inlet from the low j
    # columns. Subtract the contribution of all source columns at or above j.
    mask = (1 << width) - 1
    multiplier = phase.multiplier_at(width)
    ports = tuple(
        DyadicCarryCut(
            cut.position,
            (
                (cut.correction_chunk if correction else cut.raw_chunk)
                - multiplier * ((source >> cut.position) & mask)
            )
            & mask,
        )
        for cut in cuts
    )
    return DyadicCarryFrontier(phase, ports, width)


@dataclass(frozen=True, slots=True)
class _X15BinaryMotifSpan:
    """A one-tick repeated source span with its exact multiplication ports."""

    raw_chunk: int
    raw_carry_in: int
    raw_carry_out: int
    correction_chunk: int
    correction_carry_in: int
    correction_carry_out: int
    borrow_in: int
    borrow_out: int
    physical_chunk: int


def _one_tick_binary_motif(
    source: int, correction: int, position: int, width: int
) -> _X15BinaryMotifSpan | None:
    """Read an authenticated complete three-bit source motif in physical order."""
    if position + width > source.bit_length():
        return None
    mask = (1 << width) - 1
    source_chunk = (source & ((1 << (position + width)) - 1)) >> position
    motif = source_chunk & 7
    if motif in (0, 7) or source_chunk != motif * (mask // 7):
        return None

    low_mask = (1 << position) - 1
    raw_in, raw_low = divmod(15 * (source & low_mask), low_mask + 1)
    correction_in, correction_low = divmod(5 * (correction & low_mask), low_mask + 1)
    carry = raw_in
    result = 0
    for index in range(2):
        carry, digit = divmod(15 * motif + carry, 8)
        result |= digit << (3 * index)
    stable_carry = 15 * motif // 7
    if carry != stable_carry:
        raise ArithmeticError("binary source motif lost its carry stabilization")
    stable_digit = (15 * motif + stable_carry) & 7
    remaining = width - 6
    result |= stable_digit * (((1 << remaining) - 1) // 7) << 6

    correction_chunk = (correction & (mask << position)) >> position
    correction_value = 5 * correction_chunk + correction_in
    correction_out, correction_chunk = divmod(correction_value, mask + 1)
    borrow_in = int(raw_low < correction_low)
    difference = result - correction_chunk - borrow_in
    return _X15BinaryMotifSpan(
        result,
        raw_in,
        stable_carry,
        correction_chunk,
        correction_in,
        correction_out,
        borrow_in,
        int(difference < 0),
        difference & mask,
    )


@dataclass(frozen=True, slots=True)
class X15LaurentCarryInProjection:
    """Historical decimal carry projection derived from an issued x15 action.

    This immutable value is observation data, not an action handle or a
    certificate for further transitions.
    """

    target: int
    places: int
    modulus: int
    lower_residue: int
    parity: int
    upper_carry: int
    remainder: int

    @classmethod
    def from_target(cls, target: int, places: int) -> X15LaurentCarryInProjection:
        """Build the one-step signed decimal cut from one exact endpoint."""
        if type(target) is not int or target < 0:
            raise ValueError("Laurent target must be a nonnegative exact integer")
        if type(places) is not int or not 1 <= places <= 4096:
            raise ValueError("Laurent projection width must be in 1..4096")
        modulus = 10**places
        lower_residue = target % modulus
        parity = lower_residue & 1
        upper_carry, remainder = divmod(15 * lower_residue - 5 * parity, modulus)
        return cls(
            target, places, modulus, lower_residue, parity, upper_carry, remainder
        )

    @property
    def next_endpoint_residue(self) -> int:
        """Return the next endpoint modulo ``10**(places-1)`` when available."""
        if (
            type(self.places) is not int
            or not 2 <= self.places <= 4096
            or type(self.modulus) is not int
            or self.modulus != 10**self.places
            or type(self.remainder) is not int
            or not 0 <= self.remainder < self.modulus
            or self.remainder % 10
        ):
            raise ValueError("Laurent projection has no signed successor window")
        return self.remainder // 10

    @property
    def next_endpoint_parity(self) -> int:
        """Read the next physical parity from a two-place signed cut."""
        return self.next_endpoint_residue & 1


@dataclass(frozen=True, slots=True)
class _X15IssuanceCertificate:
    issuer: object
    payload: tuple[object, ...]


@dataclass(frozen=True, slots=True, init=False)
class X15CarryMorphism:
    """A source-bound projection of one or more issued carry actions."""

    source: int
    ticks: int
    innovation: int
    gain: int
    denominator: int
    endpoint: int
    floor_correction: int
    centered_skew: SkewTransfer[int]
    _carry: IssuedWeightedCarry | None
    _parents: tuple[X15CarryMorphism, X15CarryMorphism] | None
    _owner: IssuedWeightedCarry
    _issuer: object
    _certificate: _X15IssuanceCertificate
    _snapshot: tuple[object, ...]

    @classmethod
    def from_carry(
        cls,
        carry: IssuedWeightedCarry,
        *,
        reserve_bits: Callable[[int], None],
    ) -> X15CarryMorphism:
        from number_compiler.sequences.antihydra.mahler_carry_quotient import (
            IssuedWeightedCarry,
        )

        if type(carry) is not IssuedWeightedCarry:
            raise TypeError("x15 morphism requires an issued weighted carry")
        if not callable(reserve_bits):
            raise TypeError("x15 morphism requires a scratch reservation hook")
        carry.require_issued()
        reserve_bits(
            8
            * (
                carry.width
                + carry.centered_source.bit_length()
                + carry.innovation.bit_length()
                + 64
            )
        )
        endpoint = carry.endpoint(carry.centered_source)
        return cls._issue(
            source=carry.centered_source,
            ticks=carry.width,
            skew=carry.skew,
            endpoint=endpoint,
            carry=carry,
            parents=None,
            owner=carry,
        )

    @classmethod
    def _issue(
        cls,
        *,
        source: int,
        ticks: int,
        skew: SkewTransfer[int],
        endpoint: int,
        carry: IssuedWeightedCarry | None,
        parents: tuple[X15CarryMorphism, X15CarryMorphism] | None,
        owner: IssuedWeightedCarry,
    ) -> X15CarryMorphism:
        from number_compiler.sequences.antihydra.mahler_carry_quotient import (
            IssuedWeightedCarry,
        )

        if (
            type(source) is not int
            or source < 0
            or type(ticks) is not int
            or ticks < 0
            or type(skew) is not SkewTransfer
            or any(
                type(value) is not int
                for value in (skew.upper, skew.offset, skew.lower)
            )
            or skew.upper <= 0
            or skew.lower <= 0
            or skew.lower & (skew.lower - 1)
            or skew.lower.bit_length() - 1 != ticks
        ):
            raise ValueError("x15 morphism has incompatible exact coefficients")
        if carry is not None:
            if type(carry) is not IssuedWeightedCarry:
                raise TypeError("x15 source requires an issued weighted carry")
            carry.require_issued()
            if carry.width != ticks or carry.gain != skew.upper or carry.skew != skew:
                raise ValueError("x15 source changed its issued tripling action")
        else:
            if (
                parents is None
                or type(parents) is not tuple
                or len(parents) != 2
                or any(type(parent) is not cls for parent in parents)
            ):
                raise TypeError("composed x15 morphism requires two issued parents")
            before, after = parents
            before.require_issued()
            after.require_issued()
            if (
                ticks != before.ticks + after.ticks
                or skew.upper != before.gain * after.gain
                or skew.lower != before.denominator * after.denominator
            ):
                raise ValueError("x15 composition changed the authenticated power")
        numerator = skew.upper * source + skew.offset
        if numerator & (skew.lower - 1) or endpoint != numerator >> ticks:
            raise ArithmeticError("x15 morphism lost its centered endpoint")
        correction = skew.upper - skew.lower - skew.offset
        if correction < 0:
            raise ArithmeticError("x15 morphism has a negative physical correction")
        physical_source = source + 1
        physical_endpoint = endpoint + 1
        if skew.upper * physical_source - correction != skew.lower * physical_endpoint:
            raise ArithmeticError("x15 morphism lost the physical floor identity")
        value = object.__new__(cls)
        fields: tuple[tuple[str, object], ...] = (
            ("source", source),
            ("ticks", ticks),
            ("innovation", skew.offset),
            ("gain", skew.upper),
            ("denominator", skew.lower),
            ("endpoint", endpoint),
            ("floor_correction", correction),
            ("centered_skew", skew),
            ("_carry", carry),
            ("_parents", parents),
            ("_owner", owner),
            ("_issuer", _X15_MORPHISM_ISSUANCE_SEAL),
        )
        for name, item in fields:
            object.__setattr__(value, name, item)
        snapshot = value.publication_payload()
        object.__setattr__(
            value,
            "_certificate",
            _X15IssuanceCertificate(_X15_MORPHISM_ISSUANCE_SEAL, snapshot),
        )
        object.__setattr__(value, "_snapshot", snapshot)
        value.require_issued()
        return value

    @property
    def integer_source(self) -> int:
        self.require_issued()
        return self.source + 1

    @property
    def integer_endpoint(self) -> int:
        self.require_issued()
        return self.endpoint + 1

    @property
    def affine_offset(self) -> int:
        self.require_issued()
        return -self.floor_correction

    def require_issued(self) -> None:
        pending: list[X15CarryMorphism] = [self]
        visited: set[int] = set()
        while pending:
            current = pending.pop()
            identity = id(current)
            if identity in visited:
                continue
            visited.add(identity)
            carry = current._carry
            parents = current._parents
            certificate = getattr(current, "_certificate", None)
            if (
                getattr(current, "_issuer", None) is not _X15_MORPHISM_ISSUANCE_SEAL
                or type(certificate) is not _X15IssuanceCertificate
                or certificate.issuer is not _X15_MORPHISM_ISSUANCE_SEAL
                or certificate.payload != current.publication_payload()
            ):
                raise ValueError("x15 morphism was not issued by its source owner")
            if current.publication_payload() != current._snapshot:
                raise ValueError("x15 morphism publication was altered")
            if (carry is None) == (parents is None):
                raise ValueError("x15 morphism lost its unique authority")
            if carry is not None:
                carry.require_issued()
                if (
                    current._owner is not carry
                    or carry.centered_source != current.source
                    or carry.width != current.ticks
                    or carry.skew != current.centered_skew
                    or carry.endpoint(current.source) != current.endpoint
                ):
                    raise ValueError("x15 morphism has another issued carry")
                continue
            assert parents is not None
            before, after = parents
            if (
                current._owner is not before._owner
                or after.source != before.endpoint
                or current.source != before.source
                or current.endpoint != after.endpoint
                or current.ticks != before.ticks + after.ticks
            ):
                raise ValueError("x15 morphism lost its chronological source seam")
            pending.append(after)
            pending.append(before)

    def coupled_integer_cut(self) -> X15IntegerCut:
        """Return the raw single-floor cut without decimal-power expansion."""
        self.require_issued()
        raw_numerator = self.gain * self.integer_source
        raw_quotient = raw_numerator >> self.ticks
        raw_remainder = raw_numerator & (self.denominator - 1)
        physical = self.integer_endpoint
        if (
            raw_remainder + self.denominator * (raw_quotient - physical)
            != self.floor_correction
        ):
            raise ArithmeticError("raw and physical cuts lost their floor correction")
        return X15IntegerCut(
            raw_quotient,
            raw_remainder,
            self.denominator,
            physical,
            self.floor_correction,
        )

    def next_laurent_carry_projection(
        self,
        places: int,
        *,
        reserve_bits: Callable[[int], None],
    ) -> X15LaurentCarryInProjection:
        """Snapshot the next physical decimal carry from this issued action."""
        self.require_issued()
        if not callable(reserve_bits):
            raise TypeError("Laurent projection requires scratch reservation")
        if type(places) is not int or not 1 <= places <= 4096:
            raise ValueError("Laurent projection width must be in 1..4096")
        reserve_bits(24 * (self.ticks + places + self.endpoint.bit_length() + 65))
        self.require_issued()
        target = self.endpoint + 1
        return X15LaurentCarryInProjection.from_target(target, places)

    def scaled_integer_pair(
        self, *, reserve_bits: Callable[[int], None]
    ) -> X15ScaledIntegerPair:
        """Materialize the exact x15/5/10 identity only on explicit demand."""
        self.require_issued()
        if not callable(reserve_bits):
            raise TypeError("scaled x15 pair requires scratch reservation")
        reserve_bits(
            24
            * (
                self.ticks
                + self.integer_source.bit_length()
                + self.floor_correction.bit_length()
                + 64
            )
        )
        five = 5**self.ticks
        raw = self.gain * five * self.integer_source
        floor = five * self.floor_correction
        physical = 10**self.ticks * self.integer_endpoint
        if raw - floor != physical:
            raise ArithmeticError("scaled x15 pair lost its physical correction")
        return X15ScaledIntegerPair(raw, floor, physical)

    def dyadic_borrow_frontier(
        self,
        positions: tuple[int, ...],
        *,
        chunk_width: int,
        reserve_bits: Callable[[int], None],
    ) -> DyadicBorrowFrontier:
        """Project the issued x15/five correction into exact dyadic chunks.

        The shared arithmetic reports the finite subtraction word
        ``15**ticks * H - 5**ticks * K``.  This morphism's sealed action and
        exact scaled endpoint identity establish that this word is
        ``10**ticks * H_ticks``; the phase object itself carries no source
        admission or future-period authority.
        """
        self.require_issued()
        if not callable(reserve_bits):
            raise TypeError("dyadic borrow projection requires scratch reservation")
        if type(chunk_width) is not int or not 1 <= chunk_width <= 4096:
            raise ValueError("dyadic borrow chunk width must be in 1..4096")
        if type(positions) is not tuple or any(
            type(position) is not int or position < 0 for position in positions
        ):
            raise ValueError("dyadic borrow positions must be nonnegative integers")
        precision = max(positions, default=0) + chunk_width
        if precision > 4096:
            raise ValueError("dyadic borrow projection exceeds 4096 bits")
        raw_phase = DyadicUnitPhase.from_exponent(15, self.ticks, precision)
        correction_phase = DyadicUnitPhase.from_exponent(5, self.ticks, precision)
        if positions and precision <= self.ticks:
            # The source-issued identity makes the difference a multiple of
            # 10**ticks. Below that boundary the two binary words agree, so
            # one product supplies both lanes and every borrow is zero.
            source = self.source + 1
            reserve_bits(
                8
                * (
                    precision
                    + source.bit_length()
                    + self.floor_correction.bit_length()
                    + len(positions) * (2 * chunk_width + 96)
                    + 96
                )
            )
            self.require_issued()
            mask = (1 << precision) - 1
            raw = (raw_phase.multiplier_at(precision) * (source & mask)) & mask
            chunk_mask = (1 << chunk_width) - 1
            cuts: dict[int, DyadicBorrowCut] = {}
            for position in set(positions):
                chunk = (raw >> position) & chunk_mask
                cuts[position] = DyadicBorrowCut(
                    position, chunk_width, chunk, chunk, 0, 0, 0
                )
            return DyadicBorrowFrontier(
                raw_phase,
                correction_phase,
                tuple(cuts[position] for position in positions),
            )
        raw_source: int | None = None
        if (
            self.ticks == 1
            and len(positions) == 1
            and chunk_width >= 48
            and chunk_width % 3 == 0
        ):
            source = self.source + 1
            correction = self.floor_correction
            reserve_bits(
                8
                * (
                    precision
                    + source.bit_length()
                    + correction.bit_length()
                    + 2 * chunk_width
                    + 192
                )
            )
            self.require_issued()
            position = positions[0]
            motif = _one_tick_binary_motif(source, correction, position, chunk_width)
            if motif is not None:
                cut = DyadicBorrowCut(
                    position,
                    chunk_width,
                    motif.raw_chunk,
                    motif.correction_chunk,
                    motif.physical_chunk,
                    motif.borrow_in,
                    motif.borrow_out,
                )
                return DyadicBorrowFrontier(raw_phase, correction_phase, (cut,))

            # The same reservation covers the exact fallback after refusal.
            raw_source = source

            def already_reserved(_bits: int) -> None:
                pass

            reserve_bits = already_reserved

        def reserve_checked(bits: int) -> None:
            reserve_bits(bits)
            self.require_issued()

        frontier = compute_dyadic_borrow_frontier(
            raw_phase,
            self.integer_source if raw_source is None else raw_source,
            correction_phase,
            self.floor_correction,
            positions,
            chunk_width=chunk_width,
            reserve_bits=reserve_checked,
        )
        return frontier

    def physical_borrow_span(
        self,
        balance: int,
        positions: tuple[int, ...],
        *,
        chunk_width: int,
        with_carries: bool = False,
        reserve_bits: Callable[[int], None],
    ) -> PhysicalBorrowSpan:
        """Demand a signed cut only after the issued prefix ledger check.

        This does not establish fractional safety or physical clock values.
        """
        self.require_issued()
        if type(balance) is not int or balance < 0:
            raise ValueError("physical span requires a nonnegative exact balance")
        carry = self._carry
        if carry is None:
            raise ValueError("physical span requires one issued carry")
        carry.require_issued()
        if balance + carry.minimum < 0:
            raise ValueError("physical span crosses the ledger boundary")
        if type(with_carries) is not bool:
            raise TypeError("carry demand must be Boolean")
        raw = correction = None
        selected = positions
        if with_carries:
            if (
                type(chunk_width) is not int
                or not 1 <= chunk_width <= 4096
                or type(positions) is not tuple
                or any(
                    type(j) is not int or j < 0 or j + 2 * chunk_width > 4096
                    for j in positions
                )
            ):
                raise ValueError(
                    "carry ports require a valid cut and outlet within 4096 bits"
                )
            # Include the outlet as a second receiving cut, so a single
            # signed frontier supplies both ports with b+b precision.
            reserve_bits(
                8
                * (
                    len(positions) * (12 * chunk_width + 512)
                    + 2 * (max(positions, default=0) + 2 * chunk_width)
                    + self.integer_source.bit_length()
                    + self.floor_correction.bit_length()
                )
            )
            self.require_issued()
            selected = positions + tuple(j + chunk_width for j in positions)
        frontier = self.dyadic_borrow_frontier(
            selected, chunk_width=chunk_width, reserve_bits=reserve_bits
        )
        if with_carries:
            raw = _span_ports(
                frontier.raw_phase,
                self.integer_source,
                frontier.cuts,
                chunk_width,
                correction=False,
            )
            correction = _span_ports(
                frontier.correction_phase,
                self.floor_correction,
                frontier.cuts,
                chunk_width,
                correction=True,
            )
            frontier = DyadicBorrowFrontier(
                frontier.raw_phase,
                frontier.correction_phase,
                frontier.cuts[: len(positions)],
            )
        self.require_issued()
        return PhysicalBorrowSpan(
            frontier,
            self.integer_endpoint,
            balance + carry.delta,
            carry.minimum,
            raw,
            correction,
        )

    def then(
        self,
        after: X15CarryMorphism,
        *,
        reserve_bits: Callable[[int], None],
    ) -> X15CarryMorphism:
        """Compose compatible complete-source morphisms chronologically."""
        self.require_issued()
        if type(after) is not X15CarryMorphism:
            raise TypeError("x15 composition requires a typed morphism")
        after.require_issued()
        if after.source != self.endpoint:
            raise ValueError("x15 morphism has an incompatible source seam")
        if not self._owner.has_same_resource_owner(after._owner):
            raise ValueError("x15 composition spans foreign resource owners")
        if not callable(reserve_bits):
            raise TypeError("x15 composition requires scratch reservation")
        reserve_bits(
            12
            * (
                self.ticks
                + after.ticks
                + self.innovation.bit_length()
                + after.innovation.bit_length()
                + 64
            )
        )
        skew = self.centered_skew.then(after.centered_skew, multiply=mul, add=add)
        result = X15CarryMorphism._issue(
            source=self.source,
            ticks=self.ticks + after.ticks,
            skew=skew,
            endpoint=after.endpoint,
            carry=None,
            parents=(self, after),
            owner=self._owner,
        )
        expected_correction = (
            after.gain * self.floor_correction
            + self.denominator * after.floor_correction
        )
        if result.floor_correction != expected_correction:
            raise ArithmeticError("x15 floor cocycle broke under composition")
        return result

    def diagonal_tower(self) -> DiagonalCarryTower:
        """Create a lazy spatial projection; allocate no decimal field yet."""
        self.require_issued()
        from number_compiler.sequences.antihydra.mahler_diagonal_carry import (
            DiagonalCarryTower,
        )

        return DiagonalCarryTower.from_morphism(self)

    def charge_projection_metrics(self, entries: tuple[tuple[str, int], ...]) -> None:
        """Validate once, then charge a bounded projection work batch."""
        self.require_issued()
        self._owner.charge_projection_metrics(entries)

    def publication_payload(self) -> tuple[object, ...]:
        """Return the immutable semantic value authenticated at publication."""
        return (
            self.source,
            self.ticks,
            self.innovation,
            self.gain,
            self.denominator,
            self.endpoint,
            self.floor_correction,
            self.centered_skew,
            self._carry,
            self._parents,
            self._owner,
            self._issuer,
        )


def issue_blank_borrow_span(
    result: ArithmeticResult,
    positions: tuple[int, ...],
    *,
    chunk_width: int,
    with_carries: bool = False,
) -> PhysicalBorrowSpan:
    """Bind requested binary subtraction ports to an issued safe blank prefix."""
    from number_compiler.hashlife.execution.dyadic_return_runs import (
        RunArithmeticWorkspace,
    )

    from .mahler_carry_quotient import project_weighted_carry
    from .runtime import ArithmeticResult

    if type(result) is not ArithmeticResult:
        raise TypeError("blank span requires an issued arithmetic result")
    result.require_source()
    if result.first_failure_index is not None or result.minimum < 0:
        raise ValueError("blank span crosses the first ledger failure")
    workspace = result.source_term.arithmetic_image()
    with RunArithmeticWorkspace.for_ledger(
        result.ledger, "antihydra_blank_borrow"
    ).scope() as scratch:
        carry = project_weighted_carry(workspace, reserve_bits=scratch.require_bits)
        if (
            carry.centered_source != 7
            or carry.width != result.returns
            or carry.delta != result.balance
            or carry.minimum != result.minimum
        ):
            raise ValueError("borrow action differs from the blank ledger")
        action = carry.x15_morphism(reserve_bits=scratch.require_bits)
        if action.integer_endpoint != result.h:
            raise ValueError("borrow action differs from the blank endpoint")
        span = action.physical_borrow_span(
            0,
            positions,
            chunk_width=chunk_width,
            with_carries=with_carries,
            reserve_bits=scratch.require_bits,
        )
        result.require_source()
        return span


def two_parent_x15_floor(
    previous: int,
    current: int,
    previous_carry: int,
    current_carry: int,
) -> TwoParentX15Floor:
    """Check the multiplication recurrence and its exact 57/4 correction."""
    values = previous, current, previous_carry, current_carry
    if any(type(value) is not int for value in values):
        raise TypeError("two-parent x15 recurrence requires exact integers")
    if (
        previous < 0
        or current < 0
        or not 0 <= previous_carry < 15
        or not 0 <= current_carry < 15
    ):
        raise ValueError("two-parent x15 ports are outside their finite domains")
    if current != 15 * previous + previous_carry:
        raise ArithmeticError("successive x15 ports have different sources")
    correction, remainder = divmod(
        3 * previous_carry + current % 4 + previous % 4,
        4,
    )
    if remainder:
        raise ArithmeticError("57/4 complementary correction is not integral")
    future = 15 * current + current_carry
    multiplication = 10 * current + 75 * previous + 5 * previous_carry + current_carry
    floor_form = 57 * current // 4 + 45 * previous // 4 + current_carry + correction
    if future != multiplication or future != floor_form:
        raise ArithmeticError("two-parent x15 recurrence lost its carry")
    return TwoParentX15Floor(future, correction)


__all__ = [
    "X15LaurentCarryInProjection",
    "TwoParentX15Floor",
    "X15CarryMorphism",
    "PhysicalBorrowSpan",
    "X15IntegerCut",
    "X15ScaledIntegerPair",
    "two_parent_x15_floor",
]
