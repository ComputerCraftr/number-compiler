"""Independent exact controls for the Antihydra gain-variable coefficient."""

from __future__ import annotations

from math import comb


def literal_gain(ticks: int, order: int, bits: int, *, excess: bool = False) -> int:
    """Evolve a full small jet and a literal integer state in parallel."""
    modulus = 1 << bits
    total = 8
    jet = [0 if excess else total, *([0] * order)]
    for tick in range(ticks):
        odd = total % 2
        total += total // 2
        jet = [
            (3 * coefficient + (jet[i - 1] if i else 0)) % modulus
            for i, coefficient in enumerate(jet)
        ]
        jet[0] = (jet[0] + ((8 if excess else 0) - odd) * (1 << tick)) % modulus
    return jet[order]


def gain_reference(
    ticks: int, order: int, bits: int, *, excess: bool = False, middle: bool = False
) -> int:
    """Use exact small binomials or a literal odd-product table at small precision."""
    modulus = 1 << bits
    if middle and bits > 8:
        raise ValueError("literal odd-product table is limited to eight bits")
    prefix = [1]
    if middle:
        for i in range(1, modulus):
            prefix.append(prefix[-1] * (i if i % 2 else 1) % modulus)

    def odd_factorial(n: int) -> int:
        unit = 1
        while n:
            blocks, remainder = divmod(n, modulus)
            unit = unit * prefix[remainder] % modulus
            if blocks % 2:
                unit = unit * prefix[-1] % modulus
            n //= 2
        return unit

    def coefficient(degree: int) -> int:
        if degree < order:
            return 0
        other = degree - order
        if middle:
            valuation = order.bit_count() + other.bit_count() - degree.bit_count()
            if valuation >= bits:
                return 0
            denominator = odd_factorial(order) * odd_factorial(other)
            choose = odd_factorial(degree) * pow(denominator, -1, modulus) << valuation
        else:
            choose = comb(degree, min(order, other))
        return (choose * pow(3, other, modulus)) % modulus

    total = 8
    answer = 0 if excess else total * coefficient(ticks)
    for tick in range(min(bits, ticks, max(0, ticks - order))):
        odd = total % 2
        total += total // 2
        answer += (
            ((8 if excess else 0) - odd) * (1 << tick) * coefficient(ticks - tick - 1)
        )
    return answer % modulus
