"""Parse exact integer, rational and radix-marked CLI seeds."""

from __future__ import annotations

import argparse
from collections.abc import Callable
from typing import TYPE_CHECKING

from number_compiler.arithmetic.contracts.family_identity import FamilyId
from number_compiler.arithmetic.contracts.input_validation import require_integer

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


def admit_marked_tick(
    args: argparse.Namespace,
    family: FamilyId | None,
    parse_index: Callable[[str, int], int],
) -> int | None:
    """Reject unsupported marked-source clocks before sizing a digit window."""
    if family is FamilyId.REVERSE_ADD:
        mode = getattr(args, "backward_source", None)
        if mode is None and (
            args.nth is None or args.seed is None or type(args.seed) is int
        ):
            return None
        from number_compiler.arithmetic.contracts.backward_source import BackwardSource
        from number_compiler.resources.budget_exhausted import BudgetExhausted

        if args.nth is None or args.seed is None:
            raise ValueError("--backward-source requires --nth and --seed")
        if mode is not None:
            args.backward_source = BackwardSource(mode)
        tick = parse_index(
            args.nth, require_integer(args.max_index_bits, "--max-index-bits", 1)
        )
        require_integer(tick, "--nth", 0)
        if tick > require_integer(args.max_steps, "--max-steps", 0):
            raise BudgetExhausted("marked source tick exceeds --max-steps")
        if (
            mode is not None
            and args.backward_source is not BackwardSource.INVERSE_RESIDUE
        ):
            require_integer(args.base, "marked binary --base", 2, 2)
            limit = 3 if args.backward_source is BackwardSource.ZERO_PADDED else 2
            require_integer(tick, "marked binary --nth", 0, limit)
        return tick
    ordinary = {
        FamilyId.DOUBLE_REVERSE,
        FamilyId.FIVE_REVERSE,
        FamilyId.TWO_REVERSE_SIX,
        FamilyId.THREE_REVERSE_SIX,
        FamilyId.TWO_REVERSE_FOURTEEN,
    }
    xor = {FamilyId.XOR2REV8, FamilyId.XOR3REV8}
    if family is None or family not in ordinary | xor or args.nth is None:
        return None
    cut = family in xor and args.xor_cut_places is not None
    if not cut and (args.seed is None or type(args.seed) is int):
        return None
    ticks = parse_index(
        args.nth, require_integer(args.max_index_bits, "--max-index-bits", 1)
    )
    if cut:
        if ticks != 2:
            raise ValueError("issued XOR cutoff requires exactly two ticks")
        return ticks
    if (family in ordinary and ticks % 2 == 0) or (family in xor and ticks == 2):
        return ticks

    from number_compiler.sequences.double_reverse.radix_window import RootSeed

    if family in xor:
        # xor_request_from_args owns the distinct cut, band and parser errors.
        return ticks
    if isinstance(args.seed, RootSeed) and args.seed.radicand.denominator == 1:
        from number_compiler.sequences.double_reverse.radix_window import exact_root

        root = exact_root(
            args.seed.radicand,
            args.seed.degree,
            args.max_state_bits,
            label=family.value,
        )
        if root is not None and root.denominator == 1:
            args.seed = root.numerator
            return ticks
    from number_compiler.sequences.double_reverse.rational import require_radix_tick

    require_radix_tick(
        ticks,
        args.max_steps,
        args.max_state_bits,
        decimal=family is FamilyId.DOUBLE_REVERSE,
    )
    raise AssertionError("invalid marked tick passed its parity check")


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


RADIX_BAND = frozenset({"spatial_band_start", "spatial_band_count"})


def marked_band(
    args: argparse.Namespace,
    family: FamilyId,
    *,
    default_tick: int | None = None,
    default_band: tuple[int, int] | None = None,
) -> tuple[int, int]:
    from number_compiler.api.observation_types import ObservationId

    if args.info not in ([], [ObservationId.SPATIAL_DIGIT_BAND.value]):
        raise ValueError("a marked band supports only spatial.digit-band")
    specified = set(getattr(args, "_specified", {}))
    if (
        specified & RADIX_BAND
        and not RADIX_BAND <= specified
        and not (family is FamilyId.DOUBLE_REVERSE and args.info)
    ):
        raise ValueError("requires --spatial-band-start and --spatial-band-count")
    band_start, band_count = args.spatial_band_start, args.spatial_band_count
    if not specified & RADIX_BAND:
        if default_band is not None:
            band_start, band_count = default_band
        elif default_tick is not None and not args.info:
            from number_compiler.api.rational_double_reverse_cli import (
                real_default_window,
            )

            band_start, band_count = real_default_window(args.seed, default_tick)
        elif family is not FamilyId.DOUBLE_REVERSE or not args.info:
            raise ValueError("requires --spatial-band-start and --spatial-band-count")
    from number_compiler.api.radix_reverse_domain import (
        marked_band_radix,
        radix_reverse_digit_bits,
    )
    from number_compiler.api.spatial_band_observation import admit_bounds

    limit = require_integer(args.max_index_bits, "--max-index-bits", 1)
    start = require_integer(band_start, "radix window start")
    count = require_integer(band_count, "radix window count", 1, 4096)
    radix = marked_band_radix(
        family, args.base if family is FamilyId.REVERSE_ADD else None
    )
    admit_bounds(
        start,
        count,
        limit,
        max_output_bits=args.max_output_bits,
        bits_per_digit=radix_reverse_digit_bits(radix),
    )
    return start, count
