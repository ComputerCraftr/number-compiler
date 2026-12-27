"""Full-adder controls for the shared mirrored pair-sum owner."""

import pytest

from number_compiler.arithmetic.fields.bit_reversal import reverse_dense_bits
from number_compiler.arithmetic.fields.radix import reverse_pair_sums, symbol_runs
from number_compiler.arithmetic.fields.run_pairing import pair_mirror_digit_runs
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.reverse_add.admission.source_images import (
    ReverseSourceImageWorkspace,
)
from number_compiler.sequences.reverse_add.carry_boundary import small_radix


def _miter_step(value: int) -> tuple[int, int, bool]:
    width = max(1, value.bit_length())
    digits = bytes((value >> position) & 1 for position in range(width))
    pair_sums = reverse_pair_sums(value, 2)
    runs, odd, visits = pair_mirror_digit_runs(symbol_runs(digits), half_only=True)
    folded = tuple(symbol for symbol, count in runs for _ in range(count))
    assert visits >= 1 and odd == bool(width & 1)
    assert folded == pair_sums[: (width + 1) // 2]
    assert pair_sums == tuple(reversed(pair_sums))
    if odd:
        assert folded[-1] == 2 * digits[width // 2]

    carry = 0
    inlets: list[int] = []
    emitted: list[int] = []
    for position in range(width):
        pair_sum = folded[min(position, width - position - 1)]
        inlets.append(carry)
        total = pair_sum + carry
        emitted.append(total & 1)
        carry = total >> 1
        assert carry in (0, 1)
    for j in range(width):
        assert emitted[j] ^ emitted[width - 1 - j] == inlets[j] ^ inlets[width - 1 - j]
    if carry:
        emitted.append(carry)
    expected = value + reverse_dense_bits(value, width)
    assert sum(digit << position for position, digit in enumerate(emitted)) == expected
    actual, stats = small_radix.portable_advance(digits, 2, 1)
    assert actual == bytes(emitted)
    assert stats[0] == 1 and stats[3] == len(emitted) - width
    return expected, carry, digits[0] == 0


def test_folded_binary_full_adder_exhaustive_small_widths() -> None:
    births: set[int] = set()
    leading_zero_reflections: set[bool] = set()
    for width in range(1, 9):
        for value in range(1 << (width - 1), 1 << width):
            _, birth, leading_zero = _miter_step(value)
            births.add(birth)
            leading_zero_reflections.add(leading_zero)
    assert births == {0, 1}
    assert leading_zero_reflections == {False, True}
    assert _miter_step(0)[0] == 0


def test_folded_binary_271_keeps_physical_fallback(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_BINARY_SHEATH", "1")
    monkeypatch.setattr(small_radix, "native_kernel", lambda: None)
    value = 271
    steps = 257
    for _ in range(steps):
        value, _, _ = _miter_step(value)
    workspace = ReverseSourceImageWorkspace(ResourceLedger(), 271, steps, base=2)
    try:
        expected = bytes(
            (value >> position) & 1 for position in range(value.bit_length())
        )
        assert bytes(workspace.iter_digits()) == expected
        counters = workspace.ledger.counters
        assert 0 < counters["reverse_small_radix_binary_sheath_attempts"] <= 64
        assert counters["reverse_small_radix_physical_rows"] == steps
        assert counters.get("reverse_small_radix_binary_powered_publications", 0) == 0
    finally:
        workspace.dispose()
        assert workspace.ledger.nodes == workspace.ledger.entries == 0
