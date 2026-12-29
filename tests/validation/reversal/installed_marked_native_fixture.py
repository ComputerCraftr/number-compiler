"""Qualify the installed fixed-marker native seam and pure fallback."""

import os
import sys
from fractions import Fraction
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

import number_compiler
from number_compiler.arithmetic.carry.h_work_meter import HWorkMeter
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields.rational_physical_cut import (
    rational_physical_cut,
)
from number_compiler.kernels import reflected_multiply_module


def literal(value: int, radix: int, multiplier: int, width: int) -> int:
    result = 0
    for _ in range(width):
        value, digit = divmod(value, radix)
        result = result * radix + digit
    assert value == 0
    return result * multiplier


def main() -> None:
    mode = sys.argv[1]
    assert mode in ("native", "pure")
    assert (
        Path(number_compiler.__file__)
        .resolve()
        .is_relative_to(Path(sys.prefix).resolve())
    )
    module = reflected_multiply_module()
    action = getattr(module, "marked_fixed_step", None)
    assert callable(action) == (mode == "native")
    calls: list[tuple[int, int, int, int]] = []

    def observed(value: int, radix: int, multiplier: int, width: int) -> int:
        assert callable(action)
        calls.append((value, radix, multiplier, width))
        emitted: object = action(value, radix, multiplier, width)
        assert type(emitted) is int
        return emitted

    if callable(action):
        for radix in range(3, 17):
            for multiplier in range(2, radix):
                for width in range(1, 5):
                    for value in (0, 1, radix**width - 1):
                        assert action(value, radix, multiplier, width) == literal(
                            value, radix, multiplier, width
                        )

        class IndexOnly:
            def __index__(self) -> int:
                return 1

        for invalid in (-1, -(2**64), 2**64 + 1, True, IndexOnly()):
            try:
                action(invalid, 10, 2, 2)
            except (TypeError, OverflowError):
                pass
            else:
                raise AssertionError("invalid source entered native marked action")

        for args in (
            (100, 10, 2, 1),
            (1, 10, 2, True),
            (1, 10, 2, 63),
            (9, 10, 3, 19),
            (1, 10, 10, 2),
        ):
            try:
                action(*args)
            except (TypeError, ValueError, OverflowError):
                pass
            else:
                raise AssertionError("invalid geometry or overflow accepted")

    os.environ["NUMBER_COMPILER_EXPERIMENTAL_MARKED_NATIVE"] = "1"
    supplied = SimpleNamespace(marked_fixed_step=observed) if callable(action) else None
    with patch(
        "number_compiler.kernels.reflected_multiply_module", return_value=supplied
    ) as loader:
        result = rational_physical_cut(
            Fraction(2), 10, 2, 2, HWorkMeter(10**12), max_state_bits=4096, ticks=2
        )
    loader.assert_called_once_with()
    assert result.value == Fraction(4, 5) and result.first_width == 0
    assert calls == ([(200, 10, 2, 3), (4, 10, 2, 2)] if mode == "native" else [])
    del os.environ["NUMBER_COMPILER_EXPERIMENTAL_MARKED_NATIVE"]
    with patch("number_compiler.kernels.reflected_multiply_module") as loader:
        baseline = rational_physical_cut(
            Fraction(2), 10, 2, 2, HWorkMeter(10**12), max_state_bits=4096
        )
        assert baseline.value == result.value
        loader.assert_not_called()
        os.environ["NUMBER_COMPILER_EXPERIMENTAL_MARKED_NATIVE"] = "1"
        try:
            rational_physical_cut(
                Fraction(2),
                10,
                2,
                2,
                HWorkMeter(baseline.work_used),
                max_state_bits=4096,
            )
        except BlockContextBudgetExceeded:
            pass
        else:
            raise AssertionError("unfunded source was admitted")
        loader.assert_not_called()


if __name__ == "__main__":
    main()
