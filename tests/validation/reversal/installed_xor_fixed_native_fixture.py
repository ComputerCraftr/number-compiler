"""Exercise installed fixed-marker native dispatch and checked source work."""

import contextlib
import io
import os
import sys
from fractions import Fraction
from types import FrameType
from unittest.mock import patch

from number_compiler.api.cli import main
from number_compiler.api.number_api import NumberCompiler
from number_compiler.arithmetic.carry import octal_spatial_action
from number_compiler.arithmetic.fields.certified_pi import PiOffset
from number_compiler.sequences.double_reverse.radix_window import RootSeed


def run() -> None:
    """Count real kernel, source and checker calls for installed requests."""
    compiler = NumberCompiler(shared_cache=False)
    kernel = octal_spatial_action.octal_word_kernel()
    selected_kernel = octal_spatial_action.octal_selected_kernel()
    if kernel is not None:
        assert selected_kernel is not None
    calls = single_calls = checker = source_scans = decoded_rows = decoded_digits = 0
    available = kernel is not None or selected_kernel is not None

    def observed(*args: int) -> tuple[tuple[int, int, int], ...]:
        nonlocal calls
        calls += 1
        assert kernel is not None
        return kernel(*args)

    def observed_selected(*args: int) -> tuple[int, int, int]:
        nonlocal calls, single_calls
        calls += 1
        single_calls += 1
        assert selected_kernel is not None
        return selected_kernel(*args)

    def profile(frame: FrameType, event: str, _arg: object) -> None:
        nonlocal checker, source_scans, decoded_rows, decoded_digits
        if event == "call":
            if frame.f_code.co_name == "check_fixed_marker_witness":
                checker += 1
            elif frame.f_code.co_name == "first_product_digit":
                source_scans += 1
            elif (
                frame.f_code.co_name == "_decode_row"
                and frame.f_code.co_filename.endswith("/octal_word.py")
            ):
                width = frame.f_locals.get("width")
                assert type(width) is int
                decoded_rows += 1
                decoded_digits += width

    sys.setprofile(profile)
    try:
        for source in (Fraction(8, 7), RootSeed(2, Fraction(2)), PiOffset(120)):
            for multiplier in (2, 3):
                os.environ.pop("NUMBER_COMPILER_REV8_WORD_RAM", None)
                reference = compiler.xor_fixed_marker_band(source, multiplier, -4, 12)
                os.environ["NUMBER_COMPILER_REV8_WORD_RAM"] = "1"
                before = calls
                before_rows = decoded_rows
                before_digits = decoded_digits
                before_scans = source_scans
                before_checker = checker
                with (
                    patch.object(
                        octal_spatial_action,
                        "octal_word_kernel",
                        return_value=observed if kernel else None,
                    ),
                    patch.object(
                        octal_spatial_action,
                        "octal_selected_kernel",
                        return_value=observed_selected if selected_kernel else None,
                    ),
                ):
                    actual = compiler.xor_fixed_marker_band(source, multiplier, -4, 12)
                    assert source_scans - before_scans == (
                        1 if isinstance(source, PiOffset) else 3
                    )
                    assert checker - before_checker == 1
                    compiler.xor_fixed_marker_band(source, multiplier, -4, 21)
                assert actual == reference
                assert calls - before == int(available)
                assert decoded_rows - before_rows == int(available)
                assert decoded_digits - before_digits == 12 * int(available)
        with (
            patch.object(
                octal_spatial_action,
                "octal_word_kernel",
                return_value=observed if kernel else None,
            ),
            patch.object(
                octal_spatial_action,
                "octal_selected_kernel",
                return_value=observed_selected if selected_kernel else None,
            ),
        ):
            before = calls
            with contextlib.redirect_stdout(io.StringIO()):
                assert (
                    main(
                        [
                            "xor2rev8",
                            "--seed",
                            "120+pi",
                            "--nth",
                            "2",
                            "--xor-real-band-start",
                            "-4",
                            "--xor-real-band-count",
                            "12",
                            "--format",
                            "json",
                        ],
                        shared_cache=False,
                    )
                    == 0
                )
            assert calls - before == int(available)
            before = calls
            compiler.xor_real(Fraction(8**10 + 1, 7), 2).high_support(
                high_scan=12, fractional_digits=12
            )
            assert calls - before == int(available)
    finally:
        sys.setprofile(None)
    assert checker > 0 and source_scans > 0
    if selected_kernel is not None:
        assert single_calls == calls
    print(
        f"native_calls={calls}; checker_replays={checker}; source_scans={source_scans}; "
        f"decoded_rows={decoded_rows}; decoded_digits={decoded_digits}; single_calls={single_calls}"
    )


if __name__ == "__main__":
    run()
