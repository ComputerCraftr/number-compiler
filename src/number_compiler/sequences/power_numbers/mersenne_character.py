"""Prepared norm-one relations for the bounded M11 decision."""

from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
from math import gcd
from typing import Final, TypeAlias

from number_compiler.arithmetic.contracts.input_validation import is_object_list
from number_compiler.arithmetic.fields.morphism_core import semigroup_power
from number_compiler.arithmetic.number_theory import jacobi_symbol
from number_compiler.sequences.power_numbers.etale_factor import quadratic_mul_pair
from number_compiler.sequences.power_numbers.projected_character import (
    CharacterRow,
    decode_certificate,
    projection_modulus,
    read_certificate,
    replay_half_contradiction,
)

ASSET: Final = "kernels/mersenne_eleven_character_v1.json"
_SHA256: Final = "623a63a49037f144e23a261909b5ec1ad875af473fbd277f2afc447260e282c4"
_MAX_BYTES: Final = 4096
_MULTIPLICATIVE, _SOURCE, _PARITY = 0, 1, 2
_Pair: TypeAlias = tuple[int, int]
_Relation: TypeAlias = CharacterRow[_Pair, tuple[int, int]]


@dataclass(frozen=True, slots=True)
class MersenneCharacterWork:
    precision_bits: int
    payload_bytes: int
    weighted_rows: int
    multiplicative_rows: int
    norm_checks: int
    quadratic_products: int
    jacobi_checks: int


def _decode_row(raw: object) -> _Relation:
    if not is_object_list(raw) or len(raw) != 5:
        raise ValueError("malformed norm-one row")
    weight, kind, right, sign, terms = raw
    if (
        type(weight) is not int
        or type(kind) is not int
        or type(right) is not int
        or type(sign) is not int
        or not is_object_list(terms)
        or not 1 <= len(terms) <= 3
    ):
        raise ValueError("invalid norm-one row fields")
    result: list[tuple[_Pair, int]] = []
    occupied: set[_Pair] = set()
    for term in terms:
        if not is_object_list(term) or len(term) != 3:
            raise ValueError("malformed norm-one coordinate")
        a, b, power = term
        if (
            type(a) is not int
            or type(b) is not int
            or type(power) is not int
            or not 1 <= a <= 11
            or not 1 <= b <= 11
            or power not in (-2, -1, 1, 2)
            or (a, b) in occupied
        ):
            raise ValueError("invalid norm-one coordinate")
        occupied.add((a, b))
        result.append(((a, b), power))
    return CharacterRow(weight, (kind, sign), right, tuple(result))


class _NormOneReplay:
    def __init__(self, modulus: int, projection: int) -> None:
        self.modulus = modulus
        self.projection = projection
        self.sources: dict[_Pair, tuple[int, _Pair]] = {}
        self.products = self.multiplicative_rows = self.jacobi_checks = 0

    def source(self, coordinate: _Pair) -> tuple[int, _Pair]:
        saved = self.sources.get(coordinate)
        if saved is not None:
            return saved
        a, b = coordinate
        norm = a * a - 3 * b * b
        if gcd(norm, self.modulus) != 1:
            raise ValueError("norm-one source denominator is not a unit")
        inverse = pow(norm, -1, self.modulus)
        phi = (
            (a * a + 3 * b * b) * inverse % self.modulus,
            2 * a * b * inverse % self.modulus,
        )
        checked = (norm, phi)
        self.sources[coordinate] = checked
        return checked

    def multiply(self, left: _Pair, right: _Pair) -> _Pair:
        self.products += 1
        return quadratic_mul_pair(left, right, 3, self.modulus)

    def verify(self, row: _Relation) -> bool:
        kind, sign = row.kind
        if kind == _MULTIPLICATIVE:
            if sign not in (-1, 1) or row.right != 0:
                return False
            product: _Pair | None = None
            for coordinate, exponent in row.terms:
                _, (real, imaginary) = self.source(coordinate)
                base = (real, imaginary if exponent > 0 else -imaginary % self.modulus)
                term = semigroup_power(base, abs(exponent), compose=self.multiply)
                product = term if product is None else self.multiply(product, term)
            self.multiplicative_rows += 1
            return product == (sign % self.modulus, 0)
        if sign != 0 or len(row.terms) != 1:
            return False
        coordinate, exponent = row.terms[0]
        norm, phi = self.source(coordinate)
        if kind == _SOURCE:
            self.jacobi_checks += 1
            return (
                coordinate == (1, 1)
                and exponent == row.right == 1
                and phi == (self.modulus - 2, self.modulus - 1)
                and jacobi_symbol(norm, self.modulus) == -1
            )
        if kind != _PARITY or exponent != self.projection // 2:
            return False
        self.jacobi_checks += 1
        parity = jacobi_symbol(norm, self.modulus)
        return parity != 0 and row.right == (0 if parity == 1 else exponent)


def check_mersenne_character(
    exponent: int, payload: bytes
) -> MersenneCharacterWork | None:
    """Verify unit norms, signed products, and the weighted contradiction."""
    if type(exponent) is not int or exponent != 11:
        return None
    candidate = (1 << exponent) - 1
    try:
        record = decode_certificate(
            payload,
            max_bytes=_MAX_BYTES,
            keys={"version", "family", "parameter", "candidate", "precision", "rows"},
        )
        precision = record["precision"]
        rows = record["rows"]
        if (
            record["family"] != "mersenne"
            or type(record["version"]) is not int
            or record["version"] != 1
            or type(record["parameter"]) is not int
            or record["parameter"] != exponent
            or type(record["candidate"]) is not int
            or record["candidate"] != candidate
            or type(precision) is not int
            or precision != 2
            or not is_object_list(rows)
            or not 1 <= len(rows) <= 40
        ):
            return None
        projection = projection_modulus(precision, exponent)
        if projection is None:
            return None
        verifier = _NormOneReplay(candidate, projection)
        if not replay_half_contradiction(
            (_decode_row(row) for row in rows), projection, verifier.verify
        ):
            return None
    except ValueError:
        return None
    return MersenneCharacterWork(
        precision,
        len(payload),
        len(rows),
        verifier.multiplicative_rows,
        len(verifier.sources),
        verifier.products,
        verifier.jacobi_checks,
    )


def issued_mersenne_character(exponent: int) -> MersenneCharacterWork | None:
    if type(exponent) is not int or exponent != 11:
        return None
    payload = read_certificate(ASSET, _MAX_BYTES)
    if payload is None or sha256(payload).hexdigest() != _SHA256:
        return None
    return check_mersenne_character(exponent, payload)
