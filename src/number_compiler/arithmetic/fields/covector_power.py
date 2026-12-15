"""Finite cyclic actions on homogeneous forms over Z/5^k.

A matrix is a supplied spatial action. Only the caller may certify a physical
return. The support and its stabilizer are independent of the query horizon.
"""

from __future__ import annotations

from dataclasses import dataclass
from math import gcd, lcm

from number_compiler.arithmetic.automata.pointed_cauchy import principal_power
from number_compiler.arithmetic.contracts.input_validation import (
    is_exact_integer_tuple,
    require_integer,
)
from number_compiler.arithmetic.fields.ordered_matrix import (
    Matrix2,
    homogeneous_pullback,
)

Form = tuple[int, ...]


def five_grade(ring: int) -> int:
    require_integer(ring, "covector ring", 5)
    grade = 0
    while ring % 5 == 0 and grade < 8:
        grade += 1
        ring //= 5
    if ring != 1:
        raise ValueError("covector ring must be 5**k with 1 <= k <= 8")
    return grade


def _frame(matrix: Matrix2, ring: int) -> tuple[Matrix2, Matrix2, int, int] | None:
    a, b, c, d = matrix.entries
    disc = ((a - d) ** 2 + 4 * b * c) % ring
    if disc % 5 not in (1, 4):
        return None
    root = 1 if disc % 5 == 1 else 2
    precision = 5
    while precision < ring:
        precision = min(precision**2, ring)
        root = (root - (root * root - disc) * pow(2 * root, -1, precision)) % precision
    if root**2 % ring != disc:
        raise ArithmeticError("invalid discriminant lift")
    alpha = (a + d + root) * pow(2, -1, ring) % ring
    beta = (a + d - alpha) % ring

    def row(other: int) -> tuple[int, int]:
        # A nonzero row modulo five of A - other*I is a primitive left form.
        return (a - other, b) if (a - other) % 5 or b % 5 else (c, d - other)

    u, v = row(beta)
    w, z = row(alpha)
    basis = Matrix2((u, v, w, z), ring)
    t = pow(u * z - v * w, -1, ring)
    inverse = Matrix2((z * t, -v * t, -w * t, u * t), ring)
    if basis.multiply(matrix) != Matrix2((alpha, 0, 0, beta), ring).multiply(
        basis
    ) or basis.multiply(inverse) != Matrix2.identity(ring):
        raise ArithmeticError("invalid covector frame")
    return basis, inverse, alpha, beta


def _unit_order(x: int, modulus: int) -> int:
    e = 1 if x % 5 == 1 else 2 if x % 5 == 4 else 4
    return e * (modulus // gcd(pow(x, e, modulus) - 1, modulus))


def _split_order(modes: Form, alpha: int, beta: int, ring: int) -> int:
    # At each effective precision the character support is generated
    # by one weight and the gcd of all index differences from that weight.
    groups: dict[int, tuple[int, int]] = {}
    for i, c in enumerate(modes):
        if c:
            modulus = ring // gcd(c, ring)
            anchor, gap = groups.get(modulus, (i, 0))
            groups[modulus] = anchor, gcd(gap, i - anchor)
    order = 1
    for modulus, (i, gap) in groups.items():
        weight = pow(alpha, i, modulus) * pow(beta, len(modes) - 1 - i, modulus)
        order = lcm(order, _unit_order(weight, modulus))
        if gap:
            ratio = alpha * pow(beta, -1, modulus) % modulus
            order = lcm(order, _unit_order(pow(ratio, gap, modulus), modulus))
    return order


@dataclass(frozen=True, slots=True)
class CyclicPullback:
    coefficients: Form
    order: int
    route: str
    differences: int = 0


def _principal(
    matrix: Matrix2, form: Form, count: int, ring: int, grade: int
) -> CyclicPullback:
    # The exponent of GL2(F5) divides lcm(24,20) by Jordan form.
    # Use its actual residue order so the remaining operator is principal.
    residue = Matrix2(matrix.entries, 5)
    step = 120
    for p in (2, 3, 5):
        while step % p == 0 and residue.power(step // p) == Matrix2.identity(5):
            step //= p
    principal = matrix.power(step)
    if Matrix2(principal.entries, 5) != Matrix2.identity(5):
        raise ArithmeticError("principal return did not close")
    moved = homogeneous_pullback(form, principal)
    content = gcd(ring, *(a - b for a, b in zip(form, moved, strict=True)))
    # (I+D)^5-I = 5D times an invertible operator congruent to I mod 5.
    # Thus each fifth power raises a surviving first difference by one grade.
    order = step * (ring // content)
    for p in (2, 3, 5):
        while (
            order % p == 0
            and homogeneous_pullback(form, matrix.power(order // p)) == form
        ):
            order //= p
    turns, tail = divmod(count % order, step)
    result, terms = principal_power(
        form, turns, 5, grade, lambda v: homogeneous_pullback(v, principal)
    )
    if tail:
        result = homogeneous_pullback(result, matrix.power(tail))
    return CyclicPullback(result, order, "principal", terms)


def cyclic_pullback(matrix: Matrix2, coefficients: Form, count: int) -> CyclicPullback:
    """Return F(A^count x) and the least positive exponent fixing F."""
    if type(matrix) is not Matrix2 or matrix.modulus is None:
        raise TypeError("a modular action is required")
    if not is_exact_integer_tuple(coefficients) or not coefficients:
        raise ValueError("a nonempty integral homogeneous form is required")
    require_integer(count, "covector power", 0)
    ring = matrix.modulus
    grade = five_grade(ring)
    a, b, c, d = matrix.entries
    if (a * d - b * c) % 5 == 0:
        raise ValueError("a cyclic covector action must be invertible")
    form = tuple(t % ring for t in coefficients)
    if len(form) == 1 or not any(form) or matrix == Matrix2.identity(ring):
        return CyclicPullback(form, 1, "fixed")
    frame = _frame(matrix, ring)
    if frame is None:
        return _principal(matrix, form, count, ring, grade)
    basis, inverse, alpha, beta = frame
    modes = homogeneous_pullback(form, inverse)
    order = _split_order(modes, alpha, beta, ring)
    turns = count % order
    if not turns:
        return CyclicPullback(form, order, "split")
    diagonal = Matrix2((pow(alpha, turns, ring), 0, 0, pow(beta, turns, ring)), ring)
    powered = homogeneous_pullback(modes, diagonal)
    return CyclicPullback(homogeneous_pullback(powered, basis), order, "split")
