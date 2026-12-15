"""Finite pointed Cauchy contraction of authenticated binary port graphs.

Adapted from Pow5's PointedCauchyPlan and Rule 30 V233's normalized
cofactor receiver (the singleton Cauchy aperture in TSP Phase 34).
Local factors are supplied as a layered finite transition graph, not as
an expanded Boolean coefficient table.  This is a finite support shortcut,
not a claim of the unrestricted tapered tensor-contraction theorem.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction
from math import prod
from typing import cast

Vector = tuple[int, ...]
Edge = tuple[int | None, int | None]
Layer = tuple[Edge, ...]
Transport = Callable[[int, int, Vector, int], Vector]
Charge = Callable[[int], None]


def _valuation(value: int, prime: int) -> int:
    if value == 0:
        raise ValueError("valuation of zero")
    result = 0
    while value % prime == 0:
        value //= prime
        result += 1
    return result


def _difference_width(gap: int, prime: int, precision: int, unit_nodes: bool) -> int:
    low, high = 1, gap + 1
    while low < high:
        middle = (low + high) // 2
        order = middle if unit_nodes else 0
        q = middle
        while q:
            q //= prime
            order += q
        if order >= precision:
            high = middle
        else:
            low = middle + 1
    return low


def _combine_nodes(
    nodes: tuple[int, ...] | list[int],
    weights: tuple[int, ...] | list[int],
    modulus: int,
) -> tuple[tuple[int, ...], tuple[int, ...]]:
    combined: dict[int, int] = {}
    for node, weight in zip(nodes, weights, strict=True):
        key = node % modulus
        combined[key] = (combined.get(key, 0) + weight) % modulus
    live_nodes = tuple(node for node, weight in combined.items() if weight)
    return live_nodes, tuple(combined[node] for node in live_nodes)


@dataclass(frozen=True, slots=True)
class CauchyPlan:
    """Integral normalized aperture; the caller must prove the support floor.

    F(w)=w**lower G(w), deg(G)<=upper-lower. The local receiver evaluates
    G directly, so no division by a potentially nonunit w**lower occurs.
    """

    lower: int
    upper: int
    prime: int
    precision: int
    nodes: tuple[int, ...]
    weights: tuple[int, ...]
    lift: int

    @classmethod
    def issue(
        cls,
        lower: int,
        upper: int,
        prime: int,
        precision: int,
        charge: Charge,
        *,
        unit_nodes: bool = False,
    ) -> CauchyPlan:
        if (
            any(type(v) is not int for v in (lower, upper, prime, precision))
            or lower < 0
            or not 0 <= upper - lower <= 4096
            or prime not in (2, 3, 5)
            or not 1 <= precision <= 4097
        ):
            raise ValueError("invalid finite Cauchy aperture")
        gap = upper - lower
        if unit_nodes or gap > 3:
            # Consecutive extrapolation nodes relative to 1 give integral
            # weights (-1)**(i-1) binom(d+1,i). Unit coordinates 1+p*i
            # additionally allow lossless global common-factor division.
            # This is finite normalized-coordinate interpolation, not
            # the unrestricted recursive Cauchy deformation.
            # For integer G, the m-th forward difference with stride h is
            # divisible by m! h**m (expand each monomial at the origin).
            # Extrapolation is therefore exact at the first precision cutoff
            # even if many higher formal degrees are present.
            count = _difference_width(gap, prime, precision, unit_nodes)
            modulus = prime**precision
            charge(count * (1 + (count + precision * prime.bit_length()) // 64))
            nodes_list: list[int] = []
            weights_list: list[int] = []
            coefficient = 1
            for i in range(1, count + 1):
                coefficient = coefficient * (count + 1 - i) // i
                weight = (coefficient if i & 1 else -coefficient) % modulus
                if weight:
                    nodes_list.append(1 + prime * i if unit_nodes else i + 1)
                    weights_list.append(weight)
            live_nodes, live_weights = _combine_nodes(nodes_list, weights_list, modulus)
            return cls(lower, upper, prime, precision, live_nodes, live_weights, 0)
        # Genuine nonzero singleton packet nodes, W(0)=1. Same coordinates
        # as the Pow5/Rule30 donor; lift in the receiver's actual prime.
        nodes = tuple(
            -((t + 2) * (t + 1) * (t - 1) // 2) for t in range(5, 5 + 4 * (gap + 1), 4)
        )
        charge((gap + 1) ** 2)
        dual = tuple(
            prod(
                (Fraction(1 - v, w - v) for v in nodes if v != w),
                start=Fraction(1),
            )
            for w in nodes
        )
        lift = max(
            (
                max(
                    0, _valuation(c.denominator, prime) - _valuation(c.numerator, prime)
                )
                for c in dual
                if c
            ),
            default=0,
        )
        live = precision + lift
        modulus = prime**live
        charge((gap + 1) * ((modulus.bit_length() + 63) // 64))
        lifted = tuple(c * prime**lift for c in dual)
        if any(c.denominator % prime == 0 for c in lifted):
            raise ArithmeticError("Cauchy weight is not integral at lifted precision")
        weights: tuple[int, ...] = tuple(
            c.numerator * cast(int, pow(c.denominator, -1, modulus)) % modulus
            for c in lifted
        )
        # Equal coordinates at the effective precision give the same source
        # response. Combine their weights before issuing any evaluation.
        live_nodes, live_weights = _combine_nodes(nodes, weights, modulus)
        return cls(lower, upper, prime, precision, live_nodes, live_weights, lift)

    def recover(self, evaluate: Callable[[int, int], Vector], charge: Charge) -> Vector:
        live = self.precision + self.lift
        modulus = self.prime**live
        result: Vector | None = None
        for point, weight in zip(self.nodes, self.weights, strict=True):
            values = evaluate(point, modulus)
            charge(len(values) * ((modulus.bit_length() + 63) // 64))
            if result is None:
                result = (0,) * len(values)
            result = tuple(
                (a + weight * b) % modulus for a, b in zip(result, values, strict=True)
            )
        assert result is not None
        divisor = self.prime**self.lift
        if any(value % divisor for value in result):
            raise ArithmeticError("Cauchy precision certificate failed")
        return tuple(value // divisor for value in result)


def contract_normalized(
    lower: int,
    upper: int,
    prime: int,
    precision: int,
    evaluate: Callable[[int, int], Vector],
    charge: Charge,
    *,
    unit_nodes: bool = False,
) -> tuple[Vector, int, int]:
    """Contract at the direct endpoint or through a bounded Cauchy plan.

    The count records interpolation nodes. A zero count means direct
    endpoint contraction, which still invokes and charges the evaluator.
    """
    if upper - lower > 3:
        return evaluate(1, prime**precision), 0, 0
    plan = CauchyPlan.issue(
        lower, upper, prime, precision, charge, unit_nodes=unit_nodes
    )
    return plan.recover(evaluate, charge), len(plan.nodes), plan.lift


@dataclass(frozen=True, slots=True)
class FaceReadout:
    values: Vector
    lower: int | None
    upper: int
    evaluations: int
    precision_lift: int
    residuals: int


def _identity_transport(_level: int, _bit: int, value: Vector, _modulus: int) -> Vector:
    return value


def contract_binary_faces(
    layers: tuple[Layer, ...],
    terminals: tuple[Vector, ...],
    *,
    prime: int,
    precision: int,
    charge: Charge,
    transport: Transport = _identity_transport,
    signed: bool = False,
) -> FaceReadout:
    """Contract a finite source-conditioned coefficient network.

    Each row has the two exact successor residuals (None is an excluded
    port). Root is the only state in layer zero. Terminal vectors are
    integral, before any precision reduction. Edge transports must be
    integral linear maps independent of the deformation coordinate w.

    The support floor follows from the minimum admitted Hamming weight;
    an upper bound is the number of free axes. Cancellation may only
    shrink this interval. At each residual, remove its own common w
    factor before contracting. A broad aperture uses the direct exact
    finite-graph endpoint, not an expanded Taylor polynomial. An empty
    language issues zero; budget failure propagates to the source owner.
    """
    if (
        not terminals
        or not terminals[0]
        or len(layers) > 4096
        or (layers and len(layers[0]) != 1)
        or (not layers and len(terminals) != 1)
        or type(prime) is not int
        or prime not in (2, 3, 5)
        or type(precision) is not int
        or not 1 <= precision <= 4097
        or type(signed) is not bool
    ):
        raise ValueError("invalid binary face network")
    size = len(terminals[0])
    charge(size * len(terminals))
    if any(len(v) != size or any(type(x) is not int for x in v) for v in terminals):
        raise ValueError("invalid integral terminal vector")
    # The graph is already a residual quotient. Profiles and values are
    # scratch indexed by its existing states; no assignment-count keys.
    floors: list[tuple[int | None, ...]] = [
        tuple(0 if any(v) else None for v in terminals)
    ]
    residuals = len(terminals)
    for layer in reversed(layers):
        following = floors[-1]
        local: list[int | None] = []
        charge(3 * len(layer))
        for row in layer:
            if len(row) != 2:
                raise ValueError("binary residual requires two ports")
            choices: list[int] = []
            for bit, target in enumerate(row):
                if target is None:
                    continue
                if type(target) is not int or not 0 <= target < len(following):
                    raise ValueError("binary residual target is foreign")
                child = following[target]
                if child is not None:
                    choices.append(child + bit)
            local.append(min(choices) if choices else None)
        floors.append(tuple(local))
        residuals += len(layer)
    lower = floors[-1][0]
    depth = len(layers)
    # A globally excluded one-port supplies only a fixed endpoint factor.
    # Puncture it before computing the actual deformation support.
    fixed_zero = tuple(all(row[1] is None for row in layer) for layer in layers)
    upper = depth - sum(fixed_zero)
    if lower is None:
        return FaceReadout((0,) * size, None, upper, 0, 0, residuals)

    def evaluate(w: int, modulus: int) -> Vector:
        zero = (0,) * size
        values = tuple(tuple(x % modulus for x in v) for v in terminals)
        z = -1 if signed else 2 - w
        limbs = (modulus.bit_length() + 63) // 64
        for level in range(depth - 1, -1, -1):
            layer = layers[level]
            child_floor = floors[depth - level - 1]
            row_floor = floors[depth - level]
            following_values: list[Vector] = []
            for row, floor in zip(layer, row_floor, strict=True):
                charge(max(1, size * limbs))
                if floor is None:
                    following_values.append(zero)
                    continue
                value = zero
                for bit, target in enumerate(row):
                    if target is None:
                        continue
                    child = child_floor[target]
                    if child is None:
                        continue
                    shift = child + bit - floor
                    if shift < 0:
                        raise ArithmeticError("invalid normalized residual floor")
                    zero_weight = (-1 if signed else 1) if fixed_zero[level] else z
                    coefficient = (
                        pow(w, shift, modulus) * (1 if bit else zero_weight) % modulus
                    )
                    if not coefficient:
                        continue
                    charge(size * limbs * (3 + shift.bit_length()))
                    moved = transport(level, bit, values[target], modulus)
                    value = tuple(
                        (a + coefficient * b) % modulus
                        for a, b in zip(value, moved, strict=True)
                    )
                following_values.append(value)
            values = tuple(following_values)
        return values[0]

    values, evaluations, lift = contract_normalized(
        lower,
        upper,
        prime,
        precision,
        evaluate,
        charge,
    )
    return FaceReadout(values, lower, upper, evaluations, lift, residuals)


def principal_power(
    vector: Vector,
    exponent: int,
    prime: int,
    precision: int,
    action: Callable[[Vector], Vector],
) -> tuple[Vector, int]:
    """Contract a certified linear A=I+pB by its finite Newton differences.

    The j-th coefficient is (A-I)^j v, divisible by p^j. Keep only one
    normalized difference at a time. The caller proves A=I mod p on the
    entire module. A single agreement at the initial vector is insufficient.
    """
    if (
        type(exponent) is not int
        or exponent < 0
        or type(prime) is not int
        or prime not in (2, 3, 5)
        or type(precision) is not int
        or not 1 <= precision <= 4097
    ):
        raise ValueError("invalid principal action")
    modulus = prime**precision
    difference = tuple(x % modulus for x in vector)
    total = difference
    choose = 1
    divisor = 1
    terms = 0
    for j in range(1, min(exponent + 1, precision)):
        moved = action(difference)
        difference = tuple(
            (x - y) % modulus for x, y in zip(moved, difference, strict=True)
        )
        divisor *= prime
        if any(x % divisor for x in difference):
            raise ArithmeticError("principal action lost its required valuation")
        terms += 1
        if not any(difference):
            break
        choose = choose * (exponent + 1 - j) // j
        weight = choose % (modulus // divisor)
        total = tuple(
            (x + weight * y) % modulus for x, y in zip(total, difference, strict=True)
        )
    return total, terms
