"""Bounded single-coefficient contraction for a dyadic gain polynomial."""

from __future__ import annotations

from functools import lru_cache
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
        self._odd_prefix = lru_cache(maxsize=128)(self._odd_prefix_uncached)
        self.factorial_steps = 0
        self.block_reads = 0

    def _odd_prefix_uncached(self, remainder: int) -> int:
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
        self.work.charge((n - order).bit_length() + length)
        gain = pow(3, n - order, self.modulus)
        inverse_three = pow(3, -1, self.modulus)
        result: list[int] = []
        for offset in range(length):
            exponent = n - offset
            if exponent < order:
                result.append(0)
                continue
            result.append(
                0
                if valuation >= self.precision
                else (gain * unit << valuation) & self.mask
            )
            if exponent == order or offset + 1 == length:
                continue
            gain = gain * inverse_three & self.mask
            numerator, denominator = exponent - order, exponent
            numerator_v, denominator_v = _valuation(numerator), _valuation(denominator)
            unit = (
                unit
                * (numerator >> numerator_v)
                * pow((denominator >> denominator_v) & self.mask, -1, self.modulus)
                & self.mask
            )
            valuation += numerator_v - denominator_v
            if valuation < 0:
                raise ArithmeticError("negative binomial valuation")
        return result


def _small_binomial(n: int, k: int, modulus: int) -> int:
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
    if valuation >= modulus.bit_length() - 1:
        return 0
    return (numerator * pow(denominator, -1, modulus) << valuation) & mask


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
    modulus = 1 << precision
    mask = modulus - 1
    if order > horizon:
        return 0, 0, 0, "zero"
    edge_distance = min(order, horizon - order)
    if edge_distance <= 16:
        value = 0
        for offset, coefficient in enumerate(prefix):
            exponent = horizon - offset
            if exponent >= order:
                work.charge(
                    min(order, exponent - order) + (exponent - order).bit_length() + 1
                )
                value += (
                    coefficient
                    * _small_binomial(exponent, order, modulus)
                    * pow(3, exponent - order, modulus)
                )
        return value & mask, 0, 0, "edge"
    binomial = DyadicBinomial(precision, work)
    coefficients = binomial.descending_coefficients(horizon, order, len(prefix))
    value = sum(a * b for a, b in zip(prefix, coefficients, strict=True)) & mask
    return value, binomial.factorial_steps, binomial.block_reads, "dyadic-block"


def gain_prefix_extent(horizon: int, order: int, precision: int) -> int:
    """Validate a demand and return the exact necessary source-prefix extent."""
    if any(type(value) is not int for value in (horizon, order, precision)):
        raise TypeError("gain demand requires integers")
    if horizon < 0 or order < 0 or not 1 <= precision <= 128:
        raise ValueError("invalid gain coefficient demand")
    if horizon.bit_length() > 4097 or order.bit_length() > 4097:
        raise ValueError("gain index exceeds bit budget")
    return min(horizon, precision, max(0, horizon - order))
