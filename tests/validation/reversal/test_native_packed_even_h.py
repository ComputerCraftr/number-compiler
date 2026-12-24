"""Bounded local native even-radix H and chronological port controls."""

from pathlib import Path

import pytest

from tests.support.native_cpp import run_cpp_control


@pytest.mark.validation
def test_packed_even_h_interior_and_port_events(tmp_path: Path) -> None:
    root = Path("src/number_compiler/kernels/native_reverse")
    run_cpp_control(
        Path("tests/validation/reversal/native_packed_even_h.cpp"),
        tmp_path / "native-packed-even-h",
        includes=(root,),
        linked_sources=(root / "reflected_multiply_engine.cpp",),
    )


@pytest.mark.validation
@pytest.mark.parametrize(
    "radix,multiplier", [(6, 2), (6, 3), (14, 2), (10, 2), (10, 5)]
)
def test_installed_packed_even_h_batch_order(radix: int, multiplier: int) -> None:
    native = pytest.importorskip("number_compiler.kernels._reflected_multiply")
    assert hasattr(native, "packed_even_h_batch")
    divisor = radix // multiplier
    source = bytes((1, radix * radix - 1, radix + 2))
    row = source
    expected_ports: list[int] = []
    for _ in range(4):
        output: list[int] = []
        for index, current in enumerate(row):
            previous = row[index - 1]
            lp, hp = previous % radix, previous // radix
            lo, hi = current % radix, current // radix

            def carry(digit: int) -> int:
                return multiplier * digit // radix

            def digit(value: int, incoming: int) -> int:
                return (multiplier * value + incoming) % radix

            before = digit(hp, carry(lp))
            first = digit(lo, carry(hp))
            second = digit(hi, carry(lo))
            low = digit(before, carry(first))
            high = digit(first, carry(second))
            output.append(low + radix * high)
            for c1, c2, r1, r2 in (
                (carry(hp), carry(first), hp % divisor, before % divisor),
                (carry(lo), carry(second), lo % divisor, first % divisor),
            ):
                expected_ports.append(
                    (((c1 * multiplier + c2) * divisor + r1) * divisor) + r2
                )
        row = bytes(output)
    actual, ports = native.packed_even_h_batch(source, radix, multiplier, 4, 24)
    assert actual == row
    assert ports == bytes(expected_ports)
    assert native.packed_even_h_batch(source, radix, multiplier, 4, 0) == (row, b"")
    with pytest.raises(ValueError):
        native.packed_even_h_batch(source, radix, multiplier, 4, 23)
    with pytest.raises(ValueError):
        native.packed_even_h_batch(bytes((255,)), radix, multiplier, 1, 2)
    with pytest.raises(ValueError):
        native.packed_even_h_batch(source, radix, multiplier, -1, 2)
    with pytest.raises(TypeError):
        native.packed_even_h_batch(source, radix, multiplier, True, 2)
