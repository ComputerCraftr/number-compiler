"""Independent exact proposal for testing the checked backward source."""

from types import SimpleNamespace

import pytest

from number_compiler import kernels


def proposal(
    a: int, q: int, radix: int, start: int, count: int
) -> tuple[bytes, int, int, int, int, int, int]:
    inverse = pow(radix, -1, q)
    initial = state = a * pow(inverse, start, q) % q
    digits = bytearray()
    for _ in range(count):
        prior = inverse * state % q
        digits.append((radix * prior - state) // q)
        state = prior
    left, right, euclid = q, radix, 0
    while right:
        left, right = right, left % right
        euclid += 1
    products = start.bit_count() + max(0, start.bit_length() - 1)
    return bytes(digits), initial, state, inverse, euclid, products, count


def altered_proposal(
    a: int, q: int, radix: int, start: int, count: int
) -> tuple[object, ...]:
    fields = list(proposal(a, q, radix, start, count))
    original = fields[0]
    assert isinstance(original, bytes)
    digits = bytearray(original)
    digits[0] = (digits[0] + 1) % radix
    fields[0] = bytes(digits)
    return tuple(fields)


def trace_proposal_widths(monkeypatch: pytest.MonkeyPatch) -> list[int]:
    """Record every requested source width in order."""
    calls: list[int] = []

    def action(
        a: int, q: int, radix: int, start: int, count: int
    ) -> tuple[object, ...]:
        calls.append(count)
        return proposal(a, q, radix, start, count)

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX", "1")
    monkeypatch.setattr(
        kernels,
        "reverse_quotients_module",
        lambda: SimpleNamespace(backward_radix_band=action),
    )
    return calls
