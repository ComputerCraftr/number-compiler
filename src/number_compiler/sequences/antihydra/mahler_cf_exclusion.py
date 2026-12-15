"""One-sided certificates for the real CF of the complete powers of five.

Fix the polynomial before opening any source window. Successive open Gauss
cylinders are nested, so zero distinct roots is an absorbing observation.
A surviving candidate is unresolved. A root count is never a source key.
"""

from __future__ import annotations

from dataclasses import dataclass
from math import gcd

from number_compiler.arithmetic.contracts.input_validation import (
    is_exact_integer_tuple,
    require_integer,
)
from number_compiler.arithmetic.fields.ordered_matrix import Matrix2, MatrixEntries
from number_compiler.hashlife.execution.dyadic_return_runs import RunArithmeticWorkspace
from number_compiler.resources.ledger import ResourceLedger

from .mahler_continued_fraction import validate_cf_resources
from .mahler_pow5_ordered_blocks import Pow5OrderedBlockSource

Poly = tuple[int, ...]
Chain = tuple[Poly, ...]


def _derivative(poly: Poly) -> Poly:
    return tuple(i * t for i, t in enumerate(poly) if i)


def _primitive(poly: Poly) -> Poly:
    content = gcd(*poly)
    return tuple(t // content for t in poly)


def _negative_remainder(a: Poly, b: Poly) -> Poly:
    # A positive pseudo-division multiplier preserves variation signs,
    # even with a negative leading coefficient in the divisor.
    v = list(a)
    while len(v) >= len(b):
        shift = len(v) - len(b)
        x = v[-1] if b[-1] > 0 else -v[-1]
        v = [t * abs(b[-1]) for t in v]
        for i, t in enumerate(b):
            v[shift + i] -= t * x
        while v and not v[-1]:
            v.pop()
        if v:
            v = list(_primitive(tuple(v)))
    return tuple(-t for t in v)


def _sturm(poly: Poly) -> Chain:
    chain = [_primitive(poly), _primitive(_derivative(poly))]
    while len(chain[-1]) > 1:
        r = _negative_remainder(chain[-2], chain[-1])
        if not r:
            break
        chain.append(r)
    return tuple(chain)


def _side(poly: Poly, p: int, q: int, direction: int) -> int:
    # Sign of the first nonzero Taylor term at the endpoint, from inside.
    sign = 1
    while poly:
        v = poly[-1]
        power = 1
        for c in reversed(poly[:-1]):
            power *= q
            v = v * p + c * power
        if v:
            return sign if v > 0 else -sign
        poly = _derivative(poly)
        sign *= direction
    raise ArithmeticError("zero Sturm polynomial")


def _variations(chain: Chain, p: int, q: int, direction: int) -> int:
    last = 0
    changes = 0
    for poly in chain:
        sign = _side(poly, p, q, direction)
        changes += int(last * sign < 0)
        last = sign
    return changes


def _roots(chain: Chain, action: Matrix2) -> int:
    q, r, p, s = action.entries
    det = q * s - r * p
    if action.modulus is not None or abs(det) != 1 or q <= 0 or q + r <= 0:
        raise ValueError("an exact source cylinder is required")
    a, b = p + s, q + r
    if det < 0:
        p, q, a, b = a, b, p, q
    count = _variations(chain, p, q, 1) - _variations(chain, a, b, -1)
    if count < 0:
        raise ArithmeticError("inconsistent cylinder variations")
    return count


@dataclass(frozen=True, slots=True)
class CFExclusion:
    polynomial: Poly
    excluded: bool
    reason: str
    first_prefix: int | None
    action: MatrixEntries | None
    previous_roots: int | None
    remaining_roots: int | None
    source_blocks: int
    probes: int


def exclude_cf_polynomial(
    coefficients: Poly,
    *,
    ledger: ResourceLedger,
    max_coefficients: int = 4096,
    locate_first: bool = False,
    shared_cache: bool = True,
) -> CFExclusion:
    """Decide whether a source proof excludes the fixed polynomial P.

    Each decimal digit is incremented by one before use as a partial quotient.
    The optional first prefix refers to ordinary open Gauss cylinders, even
    when a global nonperiodicity proof would already exclude the polynomial.
    """
    validate_cf_resources(ledger, shared_cache)
    require_integer(max_coefficients, "CF exclusion coefficient budget", 0, 100000)
    if (
        not is_exact_integer_tuple(coefficients)
        or not 2 <= len(coefficients) <= 16
        or not coefficients[-1]
        or type(locate_first) is not bool
    ):
        raise ValueError(
            "a fixed polynomial of degree 1..15 and Boolean locator are required"
        )
    if not locate_first and len(coefficients) <= 3:
        # log_10(5) is irrational by unique factorization. Its positive
        # multiples meet each open leading-word interval arbitrarily late.
        # Thus the source contains arbitrarily long constant runs of both
        # 2 and 3. It is infinite and not eventually periodic (Lagrange).
        return CFExclusion(
            coefficients, True, "nonperiodic-source", None, None, None, None, 0, 0
        )
    scratch = RunArithmeticWorkspace.for_ledger(ledger, "mahler-cf-root")
    size = len(coefficients)
    height = max(t.bit_length() for t in coefficients)
    # Primitive subresultants are bounded by minors of order at most 2d.
    # Include intermediate pseudo-products, the chain, and endpoint powers.
    minor = 2 * size * (height + 2 * size.bit_length() + 2)
    initial = (4 * size**2 + 16 * size) * (minor + 128)
    with scratch.scope():
        scratch.require_bits(initial)
        chain = _sturm(coefficients)
        prefix = Matrix2.identity()
        live = _roots(chain, prefix)
        probes = 1
        if not live:
            return CFExclusion(
                coefficients,
                True,
                "empty-cylinder",
                0,
                prefix.entries,
                None,
                0,
                0,
                probes,
            )
        length = blocks = 0
        if max_coefficients:
            with Pow5OrderedBlockSource(
                ledger, shared_cache=shared_cache, reciprocal=True
            ) as source:
                while length < max_coefficients:
                    # Authenticate a block before examining its ordered action.
                    # Nestedness settles every interior cut of a surviving block.
                    limit = min(max_coefficients - length, 4096)
                    block = source.next_block(1 if not length else 4, limit)
                    # The issuing owner reserves the actual window. Charge
                    # the separate endpoint arithmetic before multiplying it.
                    scratch.require_bits(
                        initial + 64 * size * (length + block.coefficient_count + 64)
                    )
                    blocks += 1
                    end = prefix.multiply(block.product)
                    current = _roots(chain, end)
                    probes += 1
                    if current > live:
                        raise ArithmeticError("nested CF source gained roots")
                    if current:
                        prefix, live = end, current
                        length += block.coefficient_count
                        continue
                    lo, hi = 0, block.coefficient_count
                    while lo + 1 < hi:
                        mid = (lo + hi) // 2
                        trial = prefix.multiply(block.segment(lo, mid - lo))
                        number = _roots(chain, trial)
                        probes += 1
                        if number:
                            lo, prefix, live = mid, trial, number
                        else:
                            hi, end = mid, trial
                    return CFExclusion(
                        coefficients,
                        True,
                        "empty-cylinder",
                        length + hi,
                        end.entries,
                        live,
                        0,
                        blocks,
                        probes,
                    )
        return CFExclusion(
            coefficients,
            False,
            "unresolved",
            None,
            prefix.entries,
            None,
            live,
            blocks,
            probes,
        )
