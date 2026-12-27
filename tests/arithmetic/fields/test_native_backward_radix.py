"""The native backward remainder transport has independently checked seams."""

from pathlib import Path

import pytest

from tests.support.native_cpp import run_cpp_control

pytestmark = pytest.mark.validation


def test_native_backward_radix_source_and_order(tmp_path: Path) -> None:
    root = Path(__file__).resolve().parents[3]
    output = run_cpp_control(
        Path(__file__).with_name("native_backward_radix.cpp"),
        tmp_path / "native_backward_radix",
        includes=(root / "src/number_compiler/kernels/native_common",),
    )
    lines = output.splitlines()
    assert len(lines) == 32
    for line in lines:
        fields = line.split()
        assert len(fields) == 11
        a, q, radix, start, initial, final, inverse, euclid, products, steps = map(
            int, fields[:10]
        )
        digits = fields[10]
        assert inverse == pow(radix, -1, q)
        assert initial == a * pow(inverse, start, q) % q
        assert (a * pow(radix, start, q) * initial - a * a) % q == 0
        state = initial
        for item in digits:
            prior = state * inverse % q
            assert radix * prior == state + int(item, 16) * q
            state = prior
        assert state == final and steps == len(digits) == 24
        assert products == start.bit_count() + max(0, start.bit_length() - 1)
        left, right, turns = q, radix, 0
        while right:
            left, right = right, left % right
            turns += 1
        assert euclid == turns
