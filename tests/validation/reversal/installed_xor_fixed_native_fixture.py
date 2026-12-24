"""Exercise the installed fixed-marker native owner and its pure fallback."""

import os
from fractions import Fraction
from unittest.mock import patch

from number_compiler.api.number_api import NumberCompiler
from number_compiler.arithmetic.carry import octal_spatial_action
from number_compiler.arithmetic.fields.certified_pi import PiOffset
from number_compiler.sequences.double_reverse.radix_window import RootSeed


def run() -> None:
    """Count real installed kernel calls while checking exact fallback parity."""
    compiler = NumberCompiler(shared_cache=False)
    kernel = octal_spatial_action._word_kernel()
    calls = 0

    def observed(*args: int) -> tuple[tuple[int, int, int], ...]:
        nonlocal calls
        calls += 1
        assert kernel is not None
        return kernel(*args)

    for source in (Fraction(8, 7), RootSeed(2, Fraction(2)), PiOffset(120)):
        for multiplier in (2, 3):
            os.environ.pop("NUMBER_COMPILER_REV8_WORD_RAM", None)
            reference = compiler.xor_fixed_marker_band(source, multiplier, -4, 12)
            os.environ["NUMBER_COMPILER_REV8_WORD_RAM"] = "1"
            before = calls
            with patch.object(
                octal_spatial_action,
                "_word_kernel",
                return_value=observed if kernel else None,
            ):
                actual = compiler.xor_fixed_marker_band(source, multiplier, -4, 12)
                compiler.xor_fixed_marker_band(source, multiplier, -4, 21)
            assert actual == reference
            assert calls - before == int(kernel is not None)
    print(f"native_calls={calls}; checker_replays={18}; unsupported_width=21")


if __name__ == "__main__":
    run()
