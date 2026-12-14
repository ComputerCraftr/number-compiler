"""Bounded single-coefficient contraction for a dyadic gain polynomial."""

from __future__ import annotations

from math import comb

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded


class GainWork:
    """Charge bounded gain arithmetic before each group of operations."""

    def __init__(self, limit: int) -> None:
        if type(limit) is not int or not 0 <= limit <= 1_000_000:
            raise ValueError("gain work budget must be an integer from 0 to 1000000")
        self.limit = limit
        self.used = 0

    def charge(self, units: int) -> None:
        if self.used + units > self.limit:
            raise BlockContextBudgetExceeded("gain coefficient work budget exceeded")
        self.used += units


def _valuation(value: int) -> int:
    return (value & -value).bit_length() - 1


class DyadicBinomial:
    """Odd factorial blocks for binomial residues modulo a power of two."""

    def __init__(self, precision: int, work: GainWork | None = None) -> None:
        self.work = work if work is not None else GainWork(1_000_000)
        self.precision = precision
        self.modulus = 1 << precision
        self.mask = self.modulus - 1
        self.blocks: dict[int, tuple[int, ...]] = {
            1: (1, 2 & self.mask) if precision > 1 else (1,)
        }
        for size in range(1, precision):
            previous = self.blocks[size]
            degree = (precision - 1) // (size + 1)
            length = min(len(previous), degree + 1)
            self.work.charge(length * (len(previous) + length + 2))
            left = [(previous[i] << i) & self.mask for i in range(length)]
            right = [
                (sum(previous[k] * comb(k, i) for k in range(i, len(previous))) << i)
                & self.mask
                for i in range(length)
            ]
            self.blocks[size + 1] = tuple(
                sum(
                    left[i] * right[k - i]
                    for i in range(max(0, k - len(right) + 1), min(k + 1, len(left)))
                )
                & self.mask
                for k in range(min(degree + 1, len(left) + len(right) - 1))
            )
        self.prefix_memo: dict[int, int] = {}
        self.factorial_steps = 0
        self.block_reads = 0

    def _odd_prefix(self, remainder: int) -> int:
        cached = self.prefix_memo.get(remainder)
        if cached is not None:
            return cached
        end, start, result = remainder + 1, 0, 1
        while end > start:
            size = (end - start).bit_length() - 1
            if size == 0:
                value = start if start & 1 else 1
            else:
                offset = start >> size
                self.work.charge(len(self.blocks[size]))
                value = 0
                for coefficient in reversed(self.blocks[size]):
                    value = (value * offset + coefficient) & self.mask
            result = (result * value) & self.mask
            start += 1 << size
            self.block_reads += 1
        if len(self.prefix_memo) < 128:
            self.prefix_memo[remainder] = result
        return result

    def _odd_factorial(self, value: int) -> int:
        result = 1
        while value:
            self.work.charge(1)
            prefix = self._odd_prefix(value & self.mask)
            if self.precision == 2 and (value >> 2) & 1:
                prefix = -prefix
            result = (result * prefix) & self.mask
            value >>= 1
            self.factorial_steps += 1
        return result

    def unit_binomial(self, n: int, k: int) -> tuple[int, int]:
        valuation = k.bit_count() + (n - k).bit_count() - n.bit_count()
        divisor = self._odd_factorial(k) * self._odd_factorial(n - k) & self.mask
        unit = self._odd_factorial(n) * pow(divisor, -1, self.modulus) & self.mask
        return unit, valuation

    def descending_coefficients(self, n: int, order: int, length: int) -> list[int]:
        """Coefficients of successive powers, retaining zero-residue units."""
        if order > n:
            return [0] * length
        unit, valuation = self.unit_binomial(n, order)
        return _descending_coefficients(
            n, order, length, self.precision, unit, valuation, self.work
        )


def _small_unit_binomial(n: int, k: int, modulus: int) -> tuple[int, int]:
    """Compute a short binomial with separate odd units and two-adic order."""
    k = min(k, n - k)
    numerator, denominator, valuation = 1, 1, 0
    mask = modulus - 1
    for i in range(1, k + 1):
        top = n - k + i
        top_v, bottom_v = _valuation(top), _valuation(i)
        numerator = numerator * (top >> top_v) & mask
        denominator = denominator * (i >> bottom_v) & mask
        valuation += top_v - bottom_v
    return (numerator * pow(denominator, -1, modulus)) & mask, valuation


def _descending_coefficients(
    n: int,
    order: int,
    length: int,
    precision: int,
    unit: int,
    valuation: int,
    work: GainWork,
) -> list[int]:
    """Transfer neighboring coefficients without losing vanished odd units."""
    work.charge((n - order).bit_length() + length)
    modulus = 1 << precision
    mask = modulus - 1
    gain = pow(3, n - order, modulus)
    inverse_three = pow(3, -1, modulus)
    result: list[int] = []
    for offset in range(length):
        exponent = n - offset
        if exponent < order:
            result.append(0)
            continue
        result.append(
            0 if valuation >= precision else (gain * unit << valuation) & mask
        )
        if exponent == order or offset + 1 == length:
            continue
        gain = gain * inverse_three & mask
        numerator = exponent - order
        numerator_v, denominator_v = _valuation(numerator), _valuation(exponent)
        unit = (
            unit
            * (numerator >> numerator_v)
            * pow((exponent >> denominator_v) & mask, -1, modulus)
            & mask
        )
        valuation += numerator_v - denominator_v
        if valuation < 0:
            raise ArithmeticError("negative binomial valuation")
    return result


def uses_short_gain_binomial(horizon: int, order: int, precision: int) -> bool:
    """Use the short odd-unit product at a low or top-near order."""
    return min(order, horizon - order) <= min(96, 2 * horizon.bit_length() + precision)


def contract_gain_coefficient(
    prefix: tuple[int, ...], horizon: int, order: int, precision: int, *, work: GainWork
) -> tuple[int, int, int, str]:
    """Contract an authenticated descending prefix to one gain coefficient.

    The caller owns source authentication and reserves workspace before calling.
    Returns value, odd-factorial steps, block reads, and the selected algorithm.
    """
    required = gain_prefix_extent(horizon, order, precision)
    if (
        type(prefix) is not tuple
        or not prefix
        or any(type(x) is not int for x in prefix)
    ):
        raise TypeError("gain prefix must be an integer tuple")
    if len(prefix) - 1 != required:
        raise ValueError("gain prefix has another source extent")
    coefficients, factorial_steps, block_reads, algorithm = gain_covector(
        horizon, order, precision, work=work
    )
    value = sum(a * b for a, b in zip(prefix, coefficients, strict=True))
    return value % (1 << precision), factorial_steps, block_reads, algorithm


def gain_support_is_zero(
    horizon: int, order: int, precision: int, *, work: GainWork
) -> bool:
    """Prove every weighted source coefficient vanishes by Kummer valuation.

    The initial source constant is a multiple of eight; the i-th carry
    innovation, i>=1, is a multiple of 2**(i-1). The factor 3 is a unit.
    Do not allocate odd factorial tables for an entirely dead receiver.
    """
    extent = gain_prefix_extent(horizon, order, precision)
    if order > horizon:
        return True
    # The ordinary bounded coefficient engine is cheaper for small and
    # edge demands. Only preflight a large, genuinely middle aperture.
    if horizon.bit_length() < 512 or uses_short_gain_binomial(
        horizon, order, precision
    ):
        return False
    # An odd binomial gives a live source-constant term at precision > 3.
    # Its selected bits are a subset of the horizon by Lucas's theorem.
    if precision > 3 and order & ~horizon == 0:
        return False
    limbs = (horizon.bit_length() + 63) // 64
    per_test = 1 + 3 * limbs
    if (extent + 1) * per_test > work.limit - work.used:
        return False
    selected = order.bit_count()
    for i in range(extent + 1):
        work.charge(per_test)
        n = horizon - i
        valuation = selected + (n - order).bit_count() - n.bit_count()
        if valuation + (3 if i == 0 else i - 1) < precision:
            return False
    return True


def gain_covector(
    horizon: int, order: int, precision: int, *, work: GainWork
) -> tuple[list[int], int, int, str]:
    """Compute the exact receiving coefficients for one gain demand."""
    length = gain_prefix_extent(horizon, order, precision) + 1
    if order > horizon:
        return [0], 0, 0, "zero"
    if uses_short_gain_binomial(horizon, order, precision):
        work.charge(min(order, horizon - order) + 1)
        unit, valuation = _small_unit_binomial(horizon, order, 1 << precision)
        coefficients = _descending_coefficients(
            horizon, order, length, precision, unit, valuation, work
        )
        return coefficients, 0, 0, "edge"
    binomial = DyadicBinomial(precision, work)
    coefficients = binomial.descending_coefficients(horizon, order, length)
    return coefficients, binomial.factorial_steps, binomial.block_reads, "dyadic-block"


def gain_prefix_extent(horizon: int, order: int, precision: int) -> int:
    """Validate a demand and return the exact necessary source-prefix extent."""
    if any(type(value) is not int for value in (horizon, order, precision)):
        raise TypeError("gain demand requires integers")
    if horizon < 0 or order < 0 or not 1 <= precision <= 128:
        raise ValueError("invalid gain coefficient demand")
    if horizon.bit_length() > 4097 or order.bit_length() > 4097:
        raise ValueError("gain index exceeds bit budget")
    return min(horizon, precision, max(0, horizon - order))


def centered_odd_return_coefficient(
    source_coefficients: tuple[int, ...],
    *,
    exponent: int,
    source_scale: int,
    precision: int,
    work: GainWork,
) -> int:
    """Transport one Hasse coefficient through an admitted odd return.

    The caller supplies coefficients through the selected order and the
    current dyadic scale. This contracts the polynomial action
    P -> X**exponent * P + source_scale * X**(exponent-1) at X=3+z.
    """
    if type(source_coefficients) is not tuple or not source_coefficients:
        raise TypeError("return coefficient requires ordered source coefficients")
    if any(type(value) is not int for value in source_coefficients):
        raise TypeError("return source coefficients must be exact integers")
    if any(type(value) is not int for value in (exponent, source_scale, precision)):
        raise TypeError("return coefficient coordinates must be exact integers")
    order = len(source_coefficients) - 1
    if not 1 <= exponent <= 4096 or not 1 <= precision <= 128 or order > 128:
        raise ValueError("return coefficient exceeds its arithmetic bounds")
    if type(work) is not GainWork:
        raise TypeError("return coefficient requires a work budget")
    work.charge((order + 1) * (min(exponent, order) + 1))
    modulus = 1 << precision
    result = 0
    for index, coefficient in enumerate(source_coefficients):
        degree = order - index
        if degree <= exponent:
            result += (
                coefficient
                * comb(exponent, degree)
                * pow(3, exponent - degree, modulus)
            )
    if order < exponent:
        result += (
            source_scale
            * comb(exponent - 1, order)
            * pow(3, exponent - 1 - order, modulus)
        )
    return result % modulus
