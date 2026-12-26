"""Family-first CLI parsing into typed execution and observation requests."""

from __future__ import annotations

import argparse
from collections.abc import Callable, Mapping
from dataclasses import replace
from functools import lru_cache
from typing import TYPE_CHECKING

from number_compiler.api.cli_oeis import (
    OEIS_COMMANDS,
    OEISCommand,
    OEISProjection,
    OEISRequest,
    oeis_command,
)
from number_compiler.api.cli_types import (
    IndexPresentation,
    NoObservations,
    ObservationOptions,
    PresentationOptions,
    QueryRequest,
)
from number_compiler.api.comma_entry_cli import CommaEntryRequest
from number_compiler.api.family_registry import (
    CAPABILITIES as _CAPABILITIES,
)
from number_compiler.api.family_registry import (
    FamilySpec,
)
from number_compiler.api.observation_types import (
    IndexEncoding,
    ObservationId,
    OptionGroup,
    OptionSpec,
    OptionValueKind,
    SelectorId,
    observation_id,
)
from number_compiler.api.observation_types import (
    OutputFormat as OutputFormatId,
)
from number_compiler.api.observation_views import select_views
from number_compiler.api.query_types import (
    DoubleReverseTermQuery,
    ExecutionQuery,
    FirstPalindromeQuery,
    QueryOptionError,
    ReverseAddTermQuery,
)
from number_compiler.api.rational_double_reverse_cli import (
    RationalDoubleReverseRequest,
    SquareRootDoubleReverseRequest,
    normalize_reverse_add_source,
)
from number_compiler.api.registry_cli import family_option_groups, presentation_options
from number_compiler.api.xor_issued_cut_cli import (
    normalize_xor_ordinary_seed,
    xor_request_from_args,
)
from number_compiler.arithmetic.contracts.family_identity import (
    FamilyId,
    family_id,
)
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.resources.budget_exhausted import BudgetExhausted

if TYPE_CHECKING:
    from fractions import Fraction

    from number_compiler.api.xor_issued_cut_cli import (
        XorFixedMarkerBandRequest,
        XorIssuedCutRequest,
    )
    from number_compiler.arithmetic.fields.certified_pi import PiOffset
    from number_compiler.sequences.double_reverse.radix_window import RootSeed


def cli_index_token(text: str) -> str:
    """Validate decimal syntax while deferring integer construction to admission."""
    digits = text[1:] if text and text[0] in "+-" else text
    if not digits or any(char < "0" or char > "9" for char in digits):
        raise argparse.ArgumentTypeError("expected an ASCII integer")
    digits = digits.lstrip("0") or "0"
    return "-" + digits if text.startswith("-") and digits != "0" else digits


def _index_product(left: int, right: int, max_bits: int) -> int:
    if left and right and left.bit_length() + right.bit_length() - 1 > max_bits:
        raise BudgetExhausted("index exceeds --max-index-bits")
    value = left * right
    if value.bit_length() > max_bits:
        raise BudgetExhausted("index exceeds --max-index-bits")
    return value


def bounded_index(token: str, max_bits: int) -> int:
    """Parse an explicit decimal index with bounded integer intermediates."""
    negative = token.startswith("-")
    digits = token[1:] if negative else token
    if 3 * (len(digits) - 1) >= max_bits:
        raise BudgetExhausted("index exceeds --max-index-bits")
    value = 0
    for start in range(0, len(digits), 9):
        chunk = digits[start : start + 9]
        value = _index_product(value, 10 ** len(chunk), max_bits) + int(chunk)
        if value.bit_length() > max_bits:
            raise BudgetExhausted("index exceeds --max-index-bits")
    return -value if negative else value


def power10_index(exponent: int, max_bits: int) -> int:
    """Construct 10**K by capped exponentiation, without decimal expansion."""
    require_integer(exponent, "--nth-power10", 0)
    if 3 * exponent >= max_bits:
        raise BudgetExhausted("index exceeds --max-index-bits")
    value, factor, remaining = 1, 10, exponent
    while remaining:
        if remaining & 1:
            value = _index_product(value, factor, max_bits)
        remaining >>= 1
        if remaining:
            factor = _index_product(factor, factor, max_bits)
    return value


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


def cli_radix_marked_seed(text: str) -> int | Fraction | RootSeed | PiOffset:
    """Parse bounded exact marked seeds without changing integer dispatch."""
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


def cli_integer_vector(text: str) -> tuple[int, ...]:
    """Bounded exact integer vector for a registered observation."""
    if len(text) > 1200:
        raise argparse.ArgumentTypeError("coefficient vector exceeds parser budget")
    pieces = text.split(",")
    if not 1 <= len(pieces) <= 9:
        raise argparse.ArgumentTypeError("coefficient degree must lie in 0..8")
    values = tuple(cli_integer(piece.strip()) for piece in pieces)
    if any(abs(value).bit_length() > 128 for value in values):
        raise argparse.ArgumentTypeError("coefficient exceeds 128 bits")
    return values


def _cli_big_integer_vector(text: str, length: int) -> tuple[int, ...]:
    if len(text) > 2500:
        raise argparse.ArgumentTypeError("temporal band exceeds parser budget")
    pieces = text.split(",")
    if len(pieces) != length:
        if length == 8:
            raise argparse.ArgumentTypeError(
                "projective face requires eight coordinates"
            )
        message = (
            "temporal band requires N,CUT,WIDTH,ROWS"
            if length == 4
            else "rotor requires R,Q,CUT,WIDTH,ROWS"
        )
        raise argparse.ArgumentTypeError(message)
    values = tuple(cli_integer(piece.strip()) for piece in pieces)
    if any(abs(value).bit_length() > 4096 for value in values):
        raise argparse.ArgumentTypeError("temporal band coordinate exceeds 4096 bits")
    return values


def cli_projective_face(text: str) -> tuple[int, ...]:
    return _cli_big_integer_vector(text, 8)


def cli_big_integer_vector(text: str) -> tuple[int, ...]:
    """Parse four bounded exact coordinates for a temporal source band."""
    return _cli_big_integer_vector(text, 4)


def cli_rotor_vector(text: str) -> tuple[int, ...]:
    """Parse the bounded phase, geometry and extent of a rotor request."""
    return _cli_big_integer_vector(text, 5)


class UniqueValue(argparse.Action):
    def __call__(
        self,
        parser: argparse.ArgumentParser,
        namespace: argparse.Namespace,
        values: object,
        option_string: str | None = None,
    ) -> None:
        if self.nargs == 0:
            values = self.const
        specified: dict[str, object] = getattr(namespace, "_specified", {})
        if self.dest in specified and specified[self.dest] != values:
            parser.error(f"conflicting values for {option_string}")
        specified[self.dest] = values
        namespace._specified = specified
        setattr(namespace, self.dest, values)


def parser(
    *,
    demanded_family: FamilyId | None = None,
    registry: Mapping[FamilyId, FamilySpec] | None = None,
    demanded_oeis: str | None = None,
) -> argparse.ArgumentParser:
    """Register all names while constructing only the demanded family's actions."""
    capabilities = _CAPABILITIES if registry is None else registry
    if any(
        type(family) is not FamilyId or type(spec) is not FamilySpec
        for family, spec in capabilities.items()
    ):
        raise TypeError("family registry keys and values must use typed declarations")
    if demanded_family is not None and demanded_family not in capabilities:
        unknown_family = demanded_family.value
        raise ValueError(f"unknown demanded CLI family: {unknown_family}")
    routes: Mapping[str, OEISCommand] = OEIS_COMMANDS if registry is None else {}
    if demanded_oeis is not None and demanded_oeis not in routes:
        raise ValueError(f"unknown demanded OEIS command: {demanded_oeis}")
    selected_family = demanded_oeis or (
        None if demanded_family is None else demanded_family.value
    )
    command = argparse.ArgumentParser(
        prog="number-compiler",
        description="Exact terms: number-compiler FAMILY or OEIS-ID --nth N.",
    )
    command.add_argument("--list-families", action="store_true")
    families = command.add_subparsers(dest="family")
    for family, spec in capabilities.items():
        family_name = family.value
        if family_name in routes:
            continue
        family_parser = families.add_parser(
            family_name,
            # A fixed Antihydra source must never interpret --seed as --seed-bits.
            allow_abbrev=family is not FamilyId.ANTIHYDRA,
            help=f"index unit: {spec.unit}",
            description=(
                spec.description
                or f"{family}: --nth uses {spec.unit}; term zero is the seed where applicable."
            )
            + (
                f" --events uses {spec.event_unit}."
                if spec.event_query_type is not None and spec.event_unit is not None
                else ""
            ),
        )
        if selected_family is not None and family_name != selected_family:
            continue
        _add_family_options(family_parser, spec, comma_entry=family is FamilyId.A367620)
    for route in routes.values():
        spec = capabilities[route.family]
        names = (*route.aliases, route.identifier)
        oeis_parser = families.add_parser(
            names[0],
            aliases=names[1:],
            help=f"{route.identifier.upper()}: {route.description}",
            description=(
                f"{route.identifier.upper()}: {route.description} "
                f"OEIS offset {route.offset}."
            ),
        )
        if selected_family is not None and route.identifier != selected_family:
            continue
        if route.legacy_family_options:
            _add_family_options(
                oeis_parser, spec, comma_entry=route.family is FamilyId.A367620
            )
        else:
            _add_oeis_options(oeis_parser, route, spec)
    return command


def _add_nth_selectors(add_argument: Callable[..., argparse.Action]) -> None:
    add_argument("--nth", type=cli_index_token, action=UniqueValue)
    add_argument(
        "--nth-power10",
        type=cli_index_token,
        action=UniqueValue,
        metavar="K",
        help="exact term index 10^K, with K >= 0",
    )


def _add_oeis_options(
    command: argparse.ArgumentParser, route: OEISCommand, spec: FamilySpec
) -> None:
    command.add_argument(
        "--info", action="append", choices=route.allowed_info, default=[]
    )
    _add_nth_selectors(command.add_mutually_exclusive_group(required=True).add_argument)
    for name, option in presentation_options().items():
        if name == "no_value" and not route.supports_no_value:
            continue
        if name == "format":
            option = replace(
                option, choices=(OutputFormatId.VALUE.value, OutputFormatId.JSON.value)
            )
        _add_option(command.add_argument, option)
    if route.comma_limits:
        for name in ("max_comma_states", "max_comma_work"):
            _add_option(command.add_argument, spec.parser_options()[name])
    for name, value in route.fixed_options:
        _add_option(
            command.add_argument,
            OptionSpec(value, (), name=name, help=f"fixed source value {value}"),
        )


def _add_family_options(
    command: argparse.ArgumentParser, spec: FamilySpec, *, comma_entry: bool = False
) -> None:
    options = family_option_groups(spec)
    groups = {heading: command.add_argument_group(heading) for heading in options}
    selectors = groups[OptionGroup.SELECTION].add_mutually_exclusive_group(
        required=True
    )
    _add_nth_selectors(selectors.add_argument)
    if comma_entry:
        selectors.add_argument(
            "--entry-cut",
            action=UniqueValue,
            metavar="WRAPS,OFFSET",
            help="certified phase-wrap Entry and offset, or WRAPS,COEFFICIENT,EXPONENT,COLLAR",
        )
        groups[OptionGroup.OBSERVATIONS].add_argument(
            "--entry-band",
            action=UniqueValue,
            metavar="START,COUNT",
            help="read one units-first decimal band from the certified Entry",
        )
    if spec.palindrome_search:
        selectors.add_argument(
            f"--{SelectorId.FIRST_PALINDROME.value}",
            dest="palindrome_horizon",
            type=cli_index_token,
            action=UniqueValue,
            metavar="N",
            help="first palindrome in physical generations 1 through N",
        )
    if spec.event_query_type is not None:
        selectors.add_argument(
            "--events",
            type=cli_index_token,
            action=UniqueValue,
            help="accelerated odd events; information-only query",
        )
    _add_information_option(groups[OptionGroup.OBSERVATIONS].add_argument, spec)
    for heading, declarations in options.items():
        for option in declarations:
            _add_option(groups[heading].add_argument, option)


def _add_information_option(
    add_argument: Callable[..., argparse.Action], spec: FamilySpec
) -> None:
    supported = tuple(dict.fromkeys(spec.nth_info + spec.event_info))
    help_text = "requested information; repeat for multiple observations"
    if spec.event_info:
        help_text += (
            f"; --nth: {', '.join(spec.nth_info)}"
            f"; --events: {', '.join(spec.event_info)}"
        )
    add_argument(
        "--info", action="append", choices=supported, default=[], help=help_text
    )


def _add_option(
    add_argument: Callable[..., argparse.Action], option: OptionSpec
) -> None:
    if not option.name:
        raise ValueError("registry option has no canonical name")
    kind = option.value_kind
    if kind is OptionValueKind.REPEATED_CHOICE:
        add_argument(
            option.flag, action="append", choices=option.choices, help=option.help
        )
    elif kind is OptionValueKind.CHOICE:
        add_argument(
            option.flag,
            dest=option.name,
            choices=option.choices,
            default=option.default,
            action=UniqueValue,
            help=option.help,
        )
    elif kind is OptionValueKind.BOOLEAN:
        add_argument(
            option.flag,
            dest=option.name,
            action=UniqueValue,
            nargs=0,
            const=True,
            default=option.default,
            help=option.help,
        )
    else:
        value_parser = {
            OptionValueKind.INTEGER: cli_integer,
            OptionValueKind.INTEGER_VECTOR: cli_integer_vector,
            OptionValueKind.BIG_INTEGER_VECTOR: cli_big_integer_vector,
            OptionValueKind.PROJECTIVE_FACE: cli_projective_face,
            OptionValueKind.ROTOR_VECTOR: cli_rotor_vector,
            OptionValueKind.RATIONAL: cli_rational,
            OptionValueKind.RADIX_MARKED_SEED: cli_radix_marked_seed,
            OptionValueKind.PATH: str,
        }[kind]
        add_argument(
            option.flag,
            dest=option.name,
            type=value_parser,
            default=option.default,
            action=UniqueValue,
            help=option.help,
        )


# Embedded CLI calls use the same stock option schema repeatedly.  Cache only
# its immutable argument ACTIONS, not parsed Namespaces, values, or registries.
# Direct parser() callers and synthetic registries still get independent objects.
_CANONICAL_PARSER = parser


@lru_cache(maxsize=32)
def stock_parser(
    demanded_family: FamilyId | None, demanded_oeis: str | None
) -> argparse.ArgumentParser:
    return _CANONICAL_PARSER(
        demanded_family=demanded_family, demanded_oeis=demanded_oeis
    )


def parse_request(
    argv: list[str],
    *,
    registry: Mapping[FamilyId, FamilySpec] | None = None,
) -> (
    QueryRequest
    | OEISRequest
    | CommaEntryRequest
    | RationalDoubleReverseRequest
    | SquareRootDoubleReverseRequest
    | XorIssuedCutRequest
    | XorFixedMarkerBandRequest
    | None
):
    capabilities = _CAPABILITIES if registry is None else registry
    public_name = argv[0].lower() if argv else None
    route = oeis_command(argv[0]) if argv and registry is None else None
    if route is not None and route.identifier != argv[0]:
        argv = [route.identifier, *argv[1:]]
    demanded_family: FamilyId | None = None
    if argv:
        try:
            candidate = family_id(argv[0])
        except ValueError:
            candidate = None
        if candidate in capabilities:
            demanded_family = candidate
    if registry is None and parser is _CANONICAL_PARSER:
        command = stock_parser(
            demanded_family, None if route is None else route.identifier
        )
    elif route is not None:
        command = parser(
            demanded_family=demanded_family, demanded_oeis=route.identifier
        )
    else:
        command = parser(demanded_family=demanded_family, registry=capabilities)
    args = command.parse_args(argv)
    try:
        if args.list_families:
            if args.family is not None:
                command.error("--list-families cannot be combined with a family query")
            return None
        if args.family is None:
            command.error(
                "choose a family and --nth N; use --list-families for available families"
            )
        if getattr(args, "entry_cut", None) is not None:
            return _comma_entry_request(args)
        if getattr(args, "entry_band", None) is not None:
            raise ValueError("--entry-band requires --entry-cut")
        if route is not None and not route.legacy_family_options:
            oeis_request = _oeis_request_from_args(
                args, route, capabilities[route.family]
            )
            return replace(oeis_request, public_name=public_name)
        if demanded_family is FamilyId.XOR2REV8 or demanded_family is FamilyId.XOR3REV8:
            normalize_xor_ordinary_seed(args)
            xor_request = xor_request_from_args(
                args, demanded_family, bounded_index, command
            )
            if xor_request is not None:
                return xor_request
        if (
            demanded_family is FamilyId.REVERSE_ADD
            and type(args.seed) is int
            and {"max_steps", "max_state_bits"} & set(getattr(args, "_specified", {}))
        ):
            raise ValueError("reverse-add rational limits require a noninteger seed")
        if (
            demanded_family is FamilyId.REVERSE_ADD
            and args.seed is not None
            and type(args.seed) is not int
        ):
            source = normalize_reverse_add_source(args.seed, args.max_state_bits)
            if source is None:
                raise ValueError("reverse-add supports exact rational seeds only")
            args.seed = source
            return _rational_double_reverse_request(args, demanded_family)
        if (
            demanded_family is not None
            and demanded_family
            in (
                FamilyId.DOUBLE_REVERSE,
                FamilyId.FIVE_REVERSE,
                FamilyId.TWO_REVERSE_SIX,
                FamilyId.THREE_REVERSE_SIX,
                FamilyId.TWO_REVERSE_FOURTEEN,
            )
            and args.seed is not None
            and type(args.seed) is not int
        ):
            from fractions import Fraction

            from number_compiler.sequences.double_reverse.radix_window import (
                RootSeed,
                exact_root,
            )

            if isinstance(args.seed, Fraction):
                return _rational_double_reverse_request(args, demanded_family)
            from number_compiler.arithmetic.fields.certified_pi import PiOffset

            if isinstance(args.seed, PiOffset):
                return _square_root_double_reverse_request(args, demanded_family)
            if isinstance(args.seed, RootSeed):
                root = exact_root(
                    args.seed.radicand,
                    args.seed.degree,
                    args.max_state_bits,
                    label=demanded_family.value,
                )
                if root is None:
                    return _square_root_double_reverse_request(args, demanded_family)
                args.seed = root.numerator if root.denominator == 1 else root
                if isinstance(args.seed, Fraction):
                    return _rational_double_reverse_request(args, demanded_family)
            else:
                raise ValueError("invalid radix-marked seed")
        if demanded_family in (
            FamilyId.FIVE_REVERSE,
            FamilyId.TWO_REVERSE_SIX,
            FamilyId.THREE_REVERSE_SIX,
            FamilyId.TWO_REVERSE_FOURTEEN,
        ) and {"root_band_start", "root_band_count", "max_radix_work"} & set(
            getattr(args, "_specified", {})
        ):
            raise ValueError("root band bounds require an irrational root seed")
        if demanded_family in (
            FamilyId.TWO_REVERSE_SIX,
            FamilyId.THREE_REVERSE_SIX,
            FamilyId.TWO_REVERSE_FOURTEEN,
        ) and {"spatial_band_start", "spatial_band_count"} & set(
            getattr(args, "_specified", {})
        ):
            raise ValueError(
                "spatial band bounds require an irrational root or pi source"
            )
        request = _request_from_args(args, capabilities)
        if route is not None and public_name in route.aliases:
            return replace(request, public_name=public_name)
        return request
    except BudgetExhausted as error:
        error.output_format = args.format
        raise


def _entry_coordinates(
    text: str, max_bits: int, sizes: tuple[int, ...]
) -> tuple[int, ...]:
    coordinates = text.split(",")
    if len(coordinates) not in sizes:
        raise ValueError("invalid number of Comma Entry coordinates")
    try:
        return tuple(
            bounded_index(cli_index_token(coordinate), max_bits)
            for coordinate in coordinates
        )
    except argparse.ArgumentTypeError as error:
        raise ValueError("Comma Entry coordinates require ASCII integers") from error


def _comma_entry_request(args: argparse.Namespace) -> CommaEntryRequest:
    limit = require_integer(args.max_index_bits, "--max-index-bits", 1)
    coordinates = _entry_coordinates(args.entry_cut, limit, (2, 4))
    if any(name != ObservationId.METRICS for name in args.info):
        raise ValueError("--entry-cut supports --info metrics and --entry-band")
    offset: int | tuple[int, int, int] = (
        coordinates[1]
        if len(coordinates) == 2
        else (coordinates[1], coordinates[2], coordinates[3])
    )
    band = None
    if args.entry_band is not None:
        first, count = _entry_coordinates(args.entry_band, limit, (2,))
        band = (first, count)
    return CommaEntryRequest(
        coordinates[0],
        offset,
        band,
        PresentationOptions(
            format=OutputFormatId(args.format),
            output_base=args.output_base,
            max_output_bits=args.max_output_bits,
            no_value=args.no_value,
        ),
        args.max_comma_states,
        args.max_comma_work,
        bool(args.info),
    )


def _oeis_request_from_args(
    args: argparse.Namespace, route: OEISCommand, spec: FamilySpec
) -> OEISRequest:
    limit = require_integer(args.max_index_bits, "--max-index-bits", 1)
    index, index_presentation = _nth_index(args, limit)
    if index < route.offset:
        raise ValueError(
            f"{route.identifier.upper()} index must be at least {route.offset}"
        )
    fixed = dict(route.fixed_options)
    for name, value in fixed.items():
        if getattr(args, name) != value:
            flag = "--" + name.replace("_", "-")
            raise ValueError(
                f"{flag} is fixed to {value} for {route.identifier.upper()}"
            )
    presentation = PresentationOptions(
        index=index_presentation,
        format=OutputFormatId(args.format),
        output_base=args.output_base,
        max_output_bits=args.max_output_bits,
        no_value=getattr(args, "no_value", False),
    )
    native = None
    if route.projection is OEISProjection.TERM and (
        index != 0 or route.value_at_zero is None
    ):
        execution = spec.build_term_query(index + route.index_shift, fixed)
        native = QueryRequest(
            execution,
            replace(presentation, index=IndexPresentation()),
            observations=(
                spec.term_observation.options_type(info=(ObservationId.METRICS,))
                if args.info and spec.term_observation is not None
                else NoObservations()
            ),
            max_index_bits=limit + max(0, route.index_shift).bit_length(),
        )
        _validate_request(native, frozenset(), spec)
    return OEISRequest(
        route,
        index,
        presentation,
        native,
        ObservationId.METRICS.value in args.info,
        certificate_requested=ObservationId.SAFETY_CERTIFICATE.value in args.info,
        max_comma_states=require_integer(
            getattr(args, "max_comma_states", 131_072), "--max-comma-states", 1
        ),
        max_comma_work=require_integer(
            getattr(args, "max_comma_work", 1_000_000), "--max-comma-work", 1
        ),
    )


def _nth_index(args: argparse.Namespace, limit: int) -> tuple[int, IndexPresentation]:
    if args.nth_power10 is None:
        return bounded_index(args.nth, limit), IndexPresentation()
    exponent = bounded_index(args.nth_power10, limit.bit_length())
    return (
        power10_index(exponent, limit),
        IndexPresentation(IndexEncoding.POWER10, exponent),
    )


def _rational_double_reverse_request(
    args: argparse.Namespace,
    family: FamilyId = FamilyId.DOUBLE_REVERSE,
) -> RationalDoubleReverseRequest:
    allowed = {
        "seed",
        "nth",
        "format",
        "max_output_bits",
        "max_steps",
        "max_state_bits",
        "max_index_bits",
        "output_base",
    }
    if family is FamilyId.REVERSE_ADD:
        allowed.add("base")
    if args.nth is None or args.info or set(getattr(args, "_specified", {})) - allowed:
        if family is FamilyId.DOUBLE_REVERSE:
            raise ValueError("noninteger 2rev10 supports only even --nth value queries")
        raise ValueError(f"noninteger {family.value} supports only --nth value queries")
    limit = require_integer(args.max_index_bits, "--max-index-bits", 1)
    return RationalDoubleReverseRequest(
        args.seed,
        bounded_index(args.nth, limit),
        PresentationOptions(
            format=OutputFormatId(args.format),
            output_base=args.output_base,
            max_output_bits=args.max_output_bits,
        ),
        args.max_steps,
        args.max_state_bits,
        family,
        args.base if family is FamilyId.REVERSE_ADD else 10,
    )


def _square_root_double_reverse_request(
    args: argparse.Namespace,
    family: FamilyId = FamilyId.DOUBLE_REVERSE,
) -> SquareRootDoubleReverseRequest:
    allowed = {
        "seed",
        "nth",
        "format",
        "max_output_bits",
        "max_steps",
        "max_state_bits",
        "max_index_bits",
        "spatial_band_start",
        "spatial_band_count",
        "no_value",
    }
    from number_compiler.arithmetic.fields.certified_pi import PiOffset

    is_pi = isinstance(args.seed, PiOffset)
    specified = set(getattr(args, "_specified", {}))
    spatial = {"spatial_band_start", "spatial_band_count"}
    legacy = {"root_band_start", "root_band_count"}
    allowed |= legacy | {"max_radix_work"}
    if args.nth is None or args.info not in (
        [],
        [ObservationId.SPATIAL_DIGIT_BAND.value],
    ):
        raise ValueError("root source requires --nth and a digit-band selection")
    if specified - allowed:
        raise ValueError("unsupported option for root source")
    if specified & spatial and specified & legacy:
        raise ValueError("cannot mix spatial-band and root-band options")
    selected = spatial if specified & spatial else legacy
    if (
        specified & selected
        and not selected <= specified
        and not (
            family is FamilyId.DOUBLE_REVERSE and selected == spatial and args.info
        )
    ):
        raise ValueError("requires --spatial-band-start and --spatial-band-count")
    if selected == spatial:
        band_start, band_count = args.spatial_band_start, args.spatial_band_count
    else:
        band_start = getattr(args, "root_band_start", None)
        band_count = getattr(args, "root_band_count", None)
    default_pi = is_pi and not specified & (spatial | legacy) and not args.info
    if not specified & (spatial | legacy) and not default_pi:
        if family is FamilyId.DOUBLE_REVERSE and args.info:
            band_start, band_count = args.spatial_band_start, args.spatial_band_count
        else:
            raise ValueError("requires --spatial-band-start and --spatial-band-count")
    from number_compiler.api.spatial_band_observation import admit_bounds

    limit = require_integer(args.max_index_bits, "--max-index-bits", 1)
    ticks = bounded_index(args.nth, limit)
    if default_pi:
        from number_compiler.api.rational_double_reverse_cli import pi_default_window

        band_start, band_count = pi_default_window(args.seed.offset, ticks)
    start = require_integer(band_start, "radix window start")
    count = require_integer(band_count, "radix window count", 1, 4096)
    admit_bounds(start, count, limit, max_output_bits=args.max_output_bits)
    return SquareRootDoubleReverseRequest(
        args.seed if is_pi else args.seed.radicand,
        ticks,
        PresentationOptions(
            format=OutputFormatId(args.format),
            max_output_bits=args.max_output_bits,
            no_value=True,
        ),
        args.max_steps,
        args.max_state_bits,
        start,
        count,
        1 if is_pi else args.seed.degree,
        family,
        (
            1_000_000
            if family is FamilyId.DOUBLE_REVERSE or args.max_radix_work is None
            else require_integer(args.max_radix_work, "maximum radix work", 1)
        ),
    )


def _request_from_args(
    args: argparse.Namespace,
    capabilities: Mapping[FamilyId, FamilySpec],
) -> QueryRequest:
    selected_family = family_id(args.family)
    spec = capabilities.get(selected_family)
    if spec is None:
        raise ValueError(f"unknown family: {args.family}")
    max_index_bits = require_integer(args.max_index_bits, "--max-index-bits", 1)
    event_token = getattr(args, "events", None)
    event_count = (
        None if event_token is None else bounded_index(event_token, max_index_bits)
    )
    palindrome_token = getattr(args, "palindrome_horizon", None)
    selector = (
        SelectorId.FIRST_PALINDROME
        if palindrome_token is not None
        else SelectorId.EVENTS
        if event_count is not None
        else SelectorId.NTH
    )
    index_presentation = IndexPresentation()
    if palindrome_token is not None:
        index = bounded_index(palindrome_token, max_index_bits)
    elif selector is SelectorId.EVENTS:
        if event_count is None:
            raise AssertionError("events selector lost its event count")
        index = event_count
    else:
        index, index_presentation = _nth_index(args, max_index_bits)
    execution = _execution_query(args, selector, index, spec)
    observations = _observation_query(args, selector, spec)
    presentation = PresentationOptions(
        index=index_presentation,
        format=OutputFormatId(args.format),
        output_base=args.output_base,
        max_output_bits=args.max_output_bits,
        no_value=args.no_value,
    )
    try:
        matrix = (
            spec.matrix.build(
                vars(args),
                trace=ObservationId.TEMPORAL_MATRIX_TRACE in observations.info,
            )
            if {
                ObservationId.TEMPORAL_MATRIX,
                ObservationId.TEMPORAL_MATRIX_TRACE,
            }.intersection(observations.info)
            and spec.matrix is not None
            else None
        )
        request = QueryRequest(
            execution,
            presentation,
            observations,
            max_index_bits,
            matrix,
            select_views(spec.views, selector, observations.info, vars(args)),
        )
    except QueryOptionError as exc:
        flag = spec.option_flag(
            exc.field, selector, frozenset(getattr(args, "_specified", {}))
        )
        if flag is None or str(exc).startswith(flag):
            raise
        raise ValueError(f"{flag}: {exc}") from exc
    _validate_request(request, frozenset(getattr(args, "_specified", {})), spec)
    return request


def _execution_query(
    args: argparse.Namespace,
    selector: SelectorId,
    index: int,
    spec: FamilySpec,
) -> ExecutionQuery:
    try:
        if selector is SelectorId.EVENTS:
            return spec.build_event_query(index, vars(args))
        if selector is SelectorId.FIRST_PALINDROME:
            source = spec.build_term_query(0, vars(args))
            if not isinstance(source, (ReverseAddTermQuery, DoubleReverseTermQuery)):
                raise TypeError("palindrome selector requires a reversal source")
            return FirstPalindromeQuery(source, index)
        return spec.build_term_query(index, vars(args))
    except QueryOptionError as exc:
        flag = spec.option_flag(
            exc.field, selector, frozenset(getattr(args, "_specified", {}))
        )
        if flag is None:
            raise
        if str(exc).startswith(flag):
            raise
        raise ValueError(f"{flag}: {exc}") from exc


def _observation_query(
    args: argparse.Namespace,
    selector: SelectorId,
    spec: FamilySpec,
) -> ObservationOptions:
    return spec.build_observations(
        selector,
        tuple(dict.fromkeys(observation_id(name) for name in args.info)),
        vars(args),
    )


def _validate_request(
    request: QueryRequest, specified: frozenset[str], spec: FamilySpec
) -> None:
    try:
        spec.validate_request(request, specified)
    except QueryOptionError as exc:
        flag = spec.option_flag(exc.field, request.selector, specified)
        if flag is None or str(exc).startswith(flag):
            raise
        raise ValueError(f"{flag}: {exc}") from exc


__all__ = [
    "bounded_index",
    "cli_index_token",
    "cli_integer",
    "parse_request",
    "parser",
    "power10_index",
]
