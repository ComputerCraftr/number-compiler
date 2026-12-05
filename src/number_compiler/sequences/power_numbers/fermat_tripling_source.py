"""Proof-issued fixed-tripling projection in a bounded Fermat ring.

The quotient is relative to the canonical residue at the selected source
seam. It is not a raw integer carry or a certificate for a squaring orbit.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from hashlib import sha256
from typing import Final, TypeGuard

from number_compiler.arithmetic.automata.affine_port_action import AffinePortAction
from number_compiler.arithmetic.carry.signed_weighted_carry import WeightedCarryBlock
from number_compiler.sequences.power_numbers._harmonic_authority import (
    harmonic_verified,
    issue_harmonic,
    new_harmonic_issuer,
)
from number_compiler.sequences.power_numbers.fermat_boundary_macros import (
    FermatAlgebraicRoot,
    issue_algebraic_root,
)
from number_compiler.sequences.power_numbers.projected_character import (
    decode_certificate,
    read_certificate,
)

ROOT_RECEIPT_ASSET: Final = "kernels/fermat_tripling_roots_v1.json"
ROOT_RECEIPT_EXPORT: Final = "fermat-tripling-roots-v1.json"
ROOT_RECEIPT_SESSION: Final = "Fermat_Tripling_Roots"
ROOT_RECEIPT_THEOREM: Final = "Fermat_Tripling_Roots.fermat_tripling_roots"
_ROOT_RECEIPT_SHA256: Final = (
    "4fb32cfb2884a1670bbd553ab086eba76aa3635314603e8515762d3bf5ddd9ff"
)
_ROOT_RECEIPT_SIZE: Final = 197
MAX_PROJECTION_INDEX = 8
MAX_PROJECTION_WRAP_BITS = 256
MAX_PROJECTION_STEPS = 4096


def _is_exact_object_list(value: object) -> TypeGuard[list[object]]:
    return type(value) is list


def decode_tripling_roots(payload: bytes) -> tuple[int, ...]:
    """Admit only the registered export proving each actual base-three root."""
    if (
        type(payload) is not bytes
        or len(payload) != _ROOT_RECEIPT_SIZE
        or sha256(payload).hexdigest() != _ROOT_RECEIPT_SHA256
    ):
        raise ValueError("tripling roots are not the registered proof export")
    record = decode_certificate(
        payload, max_bytes=_ROOT_RECEIPT_SIZE, keys={"version", "base", "roots"}
    )
    roots = record["roots"]
    if (
        type(record["version"]) is not int
        or record["version"] != 1
        or type(record["base"]) is not int
        or record["base"] != 3
        or not _is_exact_object_list(roots)
        or len(roots) != MAX_PROJECTION_INDEX + 1
    ):
        raise ValueError("tripling root export has invalid source coordinates")
    checked: list[int] = []
    for index, root in enumerate(roots):
        if type(root) is not int or not 0 <= root <= (1 << (1 << index)):
            raise ValueError("tripling root export has invalid source coordinates")
        checked.append(root)
    return tuple(checked)


@dataclass(frozen=True, slots=True, weakref_slot=True)
class FermatTriplingProjection:
    """Issued bounded projection of the exact source under ordinary tripling."""

    source: FermatAlgebraicRoot = field(repr=False)
    width: int
    physical_steps: int
    wrap_bits: int
    source_residue: int
    endpoint_residue: int
    canonical_source_wrap: int | None
    inlet_low: int
    inlet_high_correction: int
    _issuer: object = field(default=None, init=False, repr=False, compare=False)

    def issuer_payload(self) -> tuple[object, ...]:
        return (
            self.width,
            self.physical_steps,
            self.wrap_bits,
            self.source_residue,
            self.endpoint_residue,
            self.canonical_source_wrap,
            self.inlet_low,
            self.inlet_high_correction,
        )

    @property
    def producer_verified(self) -> bool:
        return self.source.producer_verified and harmonic_verified(
            self,
            self.issuer_payload(),
            issuer=_PROJECTION_ISSUER,
            children=(self.source,),
        )

    @property
    def modulus(self) -> int:
        return (1 << self.width) + 1

    def endpoint_bits(self, positions: tuple[int, ...]) -> tuple[int, ...]:
        """Read canonical residue bits, including the exceptional minus one."""
        if not self.producer_verified:
            raise ValueError("unissued negacyclic projection")
        if type(positions) is not tuple or any(
            type(position) is not int or not 0 <= position <= self.width
            for position in positions
        ):
            raise ValueError(
                "projection positions must lie within the canonical residue"
            )
        return tuple((self.endpoint_residue >> position) & 1 for position in positions)

    def packet(self) -> dict[str, object]:
        if not self.producer_verified:
            raise ValueError("unissued negacyclic projection")
        return {
            "matrix_report_version": 3,
            "source_authority": "issued exact Fermat exponent root",
            "source_level": self.source.level,
            "width_bits": self.width,
            "modulus": self.modulus,
            "physical_steps": self.physical_steps,
            "source_residue": self.source_residue,
            "endpoint_residue": self.endpoint_residue,
            "canonical_source_wrap_bits": self.wrap_bits,
            "canonical_source_wrap": self.canonical_source_wrap,
            "canonical_inlet_low": self.inlet_low,
            "canonical_inlet_high_correction": self.inlet_high_correction,
            "primality_authority": False,
        }


_PROJECTION_ISSUER = new_harmonic_issuer(FermatTriplingProjection)


def issue_tripling_projection(
    index: int, level: int, physical_steps: int, *, wrap_bits: int = 32
) -> FermatTriplingProjection:
    """Power the source-issued ordinary ×3 action; retain demanded wrap bits."""
    if (
        type(index) is not int
        or not 0 <= index <= MAX_PROJECTION_INDEX
        or type(level) is not int
        or level != (1 << index) - 1
        or type(physical_steps) is not int
        or not 1 <= physical_steps <= MAX_PROJECTION_STEPS
        or type(wrap_bits) is not int
        or not 0 <= wrap_bits <= MAX_PROJECTION_WRAP_BITS
    ):
        raise ValueError(
            "negacyclic projection exceeds its admitted source or work bound"
        )
    source_owner = issue_algebraic_root(index, level)
    if not source_owner.producer_verified:
        raise ValueError("unissued exact Fermat exponent root")
    width = 1 << index
    modulus = (1 << width) + 1
    payload = read_certificate(ROOT_RECEIPT_ASSET, _ROOT_RECEIPT_SIZE)
    if payload is None:
        raise ValueError("tripling root proof export is unavailable")
    source = decode_tripling_roots(payload)[index]
    # The weighted action transports the signed cut in one block. The
    # high correction is negated by the relation 2^width = -1 modulo F.
    block = WeightedCarryBlock(width, 3 * source)
    high = block.apply(0)
    inlet = block.value - (high << width)
    packed_modulus = modulus << wrap_bits
    action = AffinePortAction.reduced(packed_modulus, 3, 0).power(physical_steps)
    wrap, endpoint = divmod(action.apply(source), modulus)
    result = FermatTriplingProjection(
        source_owner,
        width,
        physical_steps,
        wrap_bits,
        source,
        endpoint,
        wrap if wrap_bits else None,
        inlet,
        -high,
    )
    issue_harmonic(
        result,
        result.issuer_payload(),
        issuer=_PROJECTION_ISSUER,
        children=(source_owner,),
    )
    if not result.producer_verified:
        raise ArithmeticError("negacyclic projection publication failed")
    return result
