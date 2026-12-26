"""Source-issued metadata for the finite five-reversal prefix observer.

The border identity describes a guarded family edge. It is not a physical
child, an actual carry choice, a repeat certificate, or a C0 continuation.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import TYPE_CHECKING, Final
from weakref import ReferenceType, ref

from number_compiler.arithmetic.contracts.family_identity import FamilyId
from number_compiler.arithmetic.contracts.scoped_handles import ArenaToken
from number_compiler.arithmetic.fields.consumer_pullback import PrefixSafety
from number_compiler.arithmetic.fields.prefix_channels import (
    GuardPrecision,
    PhysicalPrefixClock,
    PrefixChannel,
    PrefixMarginUnit,
    PrefixSelection,
    select_prefix_channels,
)
from number_compiler.hashlife.interfaces.border_macros import (
    BorderMacroIdentity,
    BorderMacroKind,
    BorderWireValue,
)

from .prefix_guard import PrefixGuardResult

if TYPE_CHECKING:
    from .term import FiveReverseTerm


FIVE_PREFIX_SIGNATURE_TAG: Final[str] = "5rev10-prefix-conditional-v1"


def five_nonoverlap_channel(name: str, clearance: int) -> PrefixChannel:
    """Describe one source-issued nonoverlap guard, without repeat authority."""
    return PrefixChannel(
        name,
        PrefixMarginUnit.DECIMAL_DIGIT,
        clearance,
        PrefixSafety(),
        1,
        GuardPrecision.CONSERVATIVE,
    )


@dataclass(frozen=True, slots=True)
class FivePrefixSignature:
    """Structural finite prefix map; source coordinates stay with the issuer."""

    width: int
    first_border: int
    second_border: int
    per_carry: tuple[int, int, int, int, int]
    border_widths: tuple[int, int, int, int, int]

    @property
    def family(self) -> FamilyId:
        return FamilyId.FIVE_REVERSE

    def wire_value(self) -> BorderWireValue:
        return (
            FIVE_PREFIX_SIGNATURE_TAG,
            self.width,
            self.first_border,
            self.second_border,
            self.per_carry,
            self.border_widths,
        )


def _identity(result: PrefixGuardResult) -> BorderMacroIdentity:
    signature = FivePrefixSignature(
        result.width,
        result.first_border,
        result.second_border,
        result.per_carry,
        result.border_widths,
    )
    return BorderMacroIdentity(FamilyId.FIVE_REVERSE, BorderMacroKind.EDGE, signature)


@dataclass(frozen=True, slots=True)
class FivePrefixCarryChoice:
    """A conditional output for a proposed, not necessarily actual carry."""

    carry: int
    prefix: int
    physical_width: int


@dataclass(frozen=True, slots=True)
class FivePrefixWidthObservation:
    """One checked physical pair, never an authorization to repeat it."""

    reversed_mod20: int
    source_width: int
    first_width: int
    second_width: int
    initial_nonoverlap_clearance: int
    effect: PrefixSafety


@dataclass(frozen=True, slots=True, eq=False)
class FivePrefixAdmission:
    """One source-bound observation with no retained owner or source integer."""

    _owner: ReferenceType[FiveReverseTerm] = field(repr=False)
    _issuer: ArenaToken = field(repr=False)
    _result: PrefixGuardResult = field(repr=False)
    identity: BorderMacroIdentity

    def validate(self, owner: FiveReverseTerm) -> PrefixGuardResult:
        from .term import FiveReverseTerm

        if type(owner) is not FiveReverseTerm or self._owner() is not owner:
            raise ValueError("prefix observation belongs to another owner")
        owner.validate_prefix_observation(self._issuer, self._result)
        if self.identity != _identity(self._result):
            raise ValueError("prefix observation no longer matches its descriptor")
        self.identity.checked_signature()
        return self._result

    def choices(self, owner: FiveReverseTerm) -> tuple[FivePrefixCarryChoice, ...]:
        result = self.validate(owner)
        if result.second_widths is None:
            raise ValueError("source-bound width menu is missing")
        return tuple(
            FivePrefixCarryChoice(carry, prefix, width)
            for carry, (prefix, width) in enumerate(
                zip(result.per_carry, result.second_widths, strict=True)
            )
        )

    def exact_prefix(self, owner: FiveReverseTerm) -> int | None:
        """Return only an unconditional singleton; no carry is guessed."""
        return self.validate(owner).exact_prefix

    def prefix_selection(
        self, owner: FiveReverseTerm, requested: int
    ) -> PrefixSelection:
        """Select one issued pair; a target head does not reissue its guard.

        Width effects do not track the next source's trailing-zero clearance.
        """
        result = self.validate(owner)
        if type(requested) is not int or requested < 0:
            raise ValueError("requested copies must be a nonnegative integer")
        if requested > 1:
            raise ValueError("prefix repetition lacks a source-bound guard")
        if result.initial_nonoverlap_clearance is None:
            raise ValueError("source-bound nonoverlap guard is missing")
        return select_prefix_channels(
            (
                five_nonoverlap_channel(
                    "five-prefix-nonoverlap", result.initial_nonoverlap_clearance
                ),
            ),
            requested,
        )

    def prefix_physical_clock(
        self, owner: FiveReverseTerm, requested: int
    ) -> PhysicalPrefixClock:
        """Read only the issued one-shot, two-physical-tick observation."""
        selection = self.prefix_selection(owner, requested)
        return PhysicalPrefixClock(selection, 2, owner.max_steps)

    def physical_width(
        self, owner: FiveReverseTerm
    ) -> FivePrefixWidthObservation | None:
        """Observe exact widths and both-step clearance for this source only."""
        result = self.validate(owner)
        if (
            result.source_width is None
            or result.first_width is None
            or result.second_widths is None
            or result.initial_nonoverlap_clearance is None
            or result.width_effect is None
        ):
            return None
        if len(set(result.second_widths)) != 1:
            return None
        # The high input prefix is reversed into this padded border. Its last
        # two digits are rev(source) mod 20; the inlet term is a multiple of 20.
        if result.first_border % 5:
            raise ArithmeticError("source prefix border is not a five-multiple")
        residue = (result.first_border // 5) % 20
        if residue == 0 or residue == 10:
            raise ArithmeticError("source prefix border has no nonzero leading digit")
        second_delta = 1 if residue % 2 else (-1 if residue == 2 else 0)
        second_width = result.first_width + second_delta
        if result.second_widths != (second_width,) * 5:
            raise ArithmeticError("suffix width differs from the guarded carry menu")
        first_delta = result.first_width - result.source_width
        expected = PrefixSafety(first_delta, min(0, first_delta)).then(
            PrefixSafety(second_delta, min(0, second_delta))
        )
        if result.width_effect != expected:
            raise ArithmeticError("physical width effect differs from guarded margin")
        return FivePrefixWidthObservation(
            residue,
            result.source_width,
            result.first_width,
            second_width,
            result.initial_nonoverlap_clearance,
            expected,
        )


def issue_five_prefix(
    owner: FiveReverseTerm, issuer: ArenaToken, width: int
) -> FivePrefixAdmission | None:
    """Observe and bind one menu to the exact live family source."""
    from .term import FiveReverseTerm

    if type(owner) is not FiveReverseTerm:
        raise TypeError("prefix issuance requires its exact family owner")
    owner.require_prefix_issuer(issuer)
    result = owner.source_prefix_after_two(width)
    if result is None:
        return None
    return FivePrefixAdmission(ref(owner), issuer, result, _identity(result))
