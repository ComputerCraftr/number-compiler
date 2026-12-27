"""Full-adder controls for the shared mirrored pair-sum owner."""

import pytest

from number_compiler.arithmetic.carry.carry_monoid import CarryFn, value_carry_fn
from number_compiler.arithmetic.carry.event_memory import pair_step_with_carry
from number_compiler.arithmetic.fields.bit_reversal import reverse_dense_bits
from number_compiler.arithmetic.fields.causal_domain import (
    CanonicalDomainArena,
    CarryDirection,
    reverse_pair_codec,
)
from number_compiler.arithmetic.fields.radix import reverse_pair_sums, symbol_runs
from number_compiler.arithmetic.fields.run_pairing import pair_mirror_digit_runs
from number_compiler.arithmetic.formula.derived import growth_bit, successor
from number_compiler.arithmetic.formula.formula import FormulaArena, root_from_values
from number_compiler.arithmetic.formula.types import RadixSpec
from number_compiler.hashlife.execution.evaluator import materialize_values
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
    # Pair-sum transport needs the ordered high-side output at the preceding
    # source pair when a new most-significant digit is born.
    output_width = width + carry
    assert len(emitted) == output_width
    actual_pairs = reverse_pair_sums(expected, 2)
    for position in range((output_width + 1) // 2):
        low_sum = folded[min(position, width - position - 1)]
        low = (low_sum + inlets[position]) % 2
        if carry and position == 0:
            transported = low + 1
        else:
            high_position = position - carry
            high_inlet = inlets[width - 1 - high_position]
            high = (folded[high_position] + high_inlet) % 2
            transported = low + high
        assert actual_pairs[position] == transported
    if output_width % 2:
        assert actual_pairs[output_width // 2] == 2 * emitted[output_width // 2]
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


def test_271_tick_six_birth_needs_preceding_high_port() -> None:
    value = 271
    for _ in range(6):
        value, _, _ = _miter_step(value)
    assert value == 4617 and value.bit_length() == 13
    digits = bytes((value >> p) & 1 for p in range(value.bit_length()))
    output, counts = small_radix.portable_advance(digits, 2, 1)
    assert counts[3] == 1 and len(output) == 14
    pairs = reverse_pair_sums(sum(bit << p for p, bit in enumerate(output)), 2)
    # At interior cut p=2 the ordered high port is old position w-p,
    # not w-1-p. Dropping the birth shift predicts 1 instead of 0.
    cut = 2
    assert (output[cut], output[13 - cut], output[12 - cut]) == (0, 0, 1)
    assert pairs[cut] == output[cut] + output[13 - cut] == 0
    assert output[cut] + output[12 - cut] == 1


def test_shared_guarded_pair_successor_uses_ordered_binary_ports() -> None:
    spec = RadixSpec(2)
    values = [*range(1, 64), 4617]
    for value in values:
        width = value.bit_length()
        source = reverse_pair_sums(value, 2)
        target, birth, carries = pair_step_with_carry(source, 2)
        expected = value + reverse_dense_bits(value, width)
        assert target == reverse_pair_sums(expected, 2)
        assert birth == expected.bit_length() - width
        assert len(carries) == width + 1 and carries[0] == 0
        for position, pair in enumerate(source):
            assert carries[position + 1] == int(pair + carries[position] >= 2)
        arena = FormulaArena()
        root = root_from_values(source, arena, spec)
        assert growth_bit(arena, root, spec) == birth
        output = successor(arena, root, spec)
        assert output.width == width + birth
        assert materialize_values(output) == target
        if output.width & 1:
            assert target[output.width // 2] in (0, 2)


def test_binary_pair_causal_alphabet_is_an_exact_local_basis() -> None:
    codec = reverse_pair_codec(2)
    assert codec.alphabet_size == 4
    assert [codec.cell(i).payload for i in range(3)] == [0, 1, 2]
    assert [value_carry_fn(i, 2) for i in range(3)] == [
        CarryFn.CONST0,
        CarryFn.ID,
        CarryFn.CONST1,
    ]
    assert [codec.conjugate_symbol(i) for i in range(4)] == [2, 1, 0, 3]
    assert not codec.cell(3).active
    assert CanonicalDomainArena(codec).carry_direction is CarryDirection.TOWARD_MSD
