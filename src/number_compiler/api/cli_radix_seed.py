"""Parse exact integer, rational and radix-marked CLI seeds."""

from __future__ import annotations

import argparse
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from fractions import Fraction

    from number_compiler.arithmetic.fields.certified_real import CertifiedReal
    from number_compiler.sequences.double_reverse.radix_window import RootSeed


def cli_integer(text: str) -> int:
    digits = text[1:] if text and text[0] in "+-" else text
    if not digits or any(char < "0" or char > "9" for char in digits):
        raise argparse.ArgumentTypeError("expected an ASCII integer")
    try:
        return int(text, 10)
    except ValueError as exc:
        raise argparse.ArgumentTypeError("integer token exceeds parser budget") from exc


def cli_rational(text: str) -> Fraction:
    """Parse a bounded exact fraction at the external input boundary."""
    from fractions import Fraction

    if len(text) > 2475 or text.count("/") != 1:
        raise argparse.ArgumentTypeError("expected a bounded fraction P/Q")
    numerator, denominator = map(cli_integer, text.split("/"))
    if denominator <= 0:
        raise argparse.ArgumentTypeError("fraction denominator must be positive")
    return Fraction(numerator, denominator)


def cli_radix_marked_seed(text: str) -> int | Fraction | RootSeed | CertifiedReal:
    """Parse bounded exact marked seeds without changing integer dispatch."""
    if text in ("phi", "(1+sqrt(5))/2"):
        from number_compiler.arithmetic.fields.certified_real import golden_ratio

        return golden_ratio()
    if text == "e" or text.endswith("+e"):
        from number_compiler.arithmetic.fields.certified_real import EOffset

        offset = 0 if text == "e" else cli_integer(text[:-2])
        if offset < 0:
            raise argparse.ArgumentTypeError("e offset must be nonnegative")
        return EOffset(offset)
    if text == "pi" or text.endswith("+pi"):
        from number_compiler.arithmetic.fields.certified_pi import PiOffset

        offset = 0 if text == "pi" else cli_integer(text[:-3])
        if offset < 0:
            raise argparse.ArgumentTypeError("pi offset must be nonnegative")
        return PiOffset(offset)
    if text.startswith(("root(", "sqrt(")) and text.endswith(")"):
        from number_compiler.sequences.double_reverse.radix_window import RootSeed

        radicand = text[5:-1]
        degree = 2
        if text.startswith("root("):
            degree_text, separator, radicand = radicand.partition(",")
            if not separator or "," in radicand:
                raise argparse.ArgumentTypeError(
                    "root requires degree and rational radicand"
                )
            degree = cli_integer(degree_text)
            if not 1 <= degree <= 64:
                raise argparse.ArgumentTypeError("root degree must be in 1..64")
        if "/" not in radicand:
            radicand += "/1"
        return RootSeed(degree, cli_rational(radicand))
    if "/" in text:
        value = cli_rational(text)
    elif "." in text:
        from fractions import Fraction

        if len(text) > 2475 or text.count(".") != 1:
            raise argparse.ArgumentTypeError("expected a bounded exact decimal")
        whole, fraction = text.split(".")
        if not fraction.isascii() or not fraction.isdecimal():
            raise argparse.ArgumentTypeError("expected decimal digits after the point")
        if whole in {"", "+", "-"}:
            whole += "0"
        value = Fraction(cli_integer(whole + fraction), 10 ** len(fraction))
    else:
        return cli_integer(text)
    return value.numerator if value.denominator == 1 else value
