"""CLI renderers derived from the canonical family capability registry."""

from __future__ import annotations

from dataclasses import fields

from number_compiler.api.cli_oeis import OEIS_COMMANDS
from number_compiler.api.cli_types import PresentationOptions, QueryRequest
from number_compiler.api.family_registry import CAPABILITIES, FamilySpec
from number_compiler.api.observation_types import (
    OBSERVATION_REGISTRY,
    OptionGroup,
    OptionSpec,
    OptionValueKind,
    OutputFormat,
    SelectorId,
    option_default,
)
from number_compiler.arithmetic.contracts.family_identity import FamilyId
from number_compiler.arithmetic.contracts.input_validation import is_exact_integer_tuple


def named_term_command(family: FamilyId) -> str:
    for route in OEIS_COMMANDS.values():
        if route.family is family and route.legacy_family_options and route.aliases:
            return route.aliases[0]
    return family.value


def family_listing() -> tuple[str, ...]:
    """Return the canonical `--list-families` lines from registered metadata."""
    lines: list[str] = []
    for family, spec in CAPABILITIES.items():
        family_name = named_term_command(family)
        lines.append(
            f"{family_name}: --nth N ({spec.unit}); info: {', '.join(spec.nth_info)}"
        )
        for option in spec.view_options().values():
            lines.append(f"  {option.flag} {'|'.join(option.choices)}")
        lines.append("  --nth-power10 K (exact index 10^K, K >= 0)")
        if spec.event_query_type is not None:
            lines.append(
                "  --events E (accelerated_odd_events); info: "
                + ", ".join(spec.event_info)
            )
        if spec.palindrome_search:
            lines.append(
                f"  --{SelectorId.FIRST_PALINDROME.value} N (positive physical generations through N)"
            )
        if spec.verify_flag is not None:
            lines.append(f"  --{spec.verify_flag.replace('_', '-')} PATH")
    lines.append("  OEIS commands (case-insensitive):")
    for route in OEIS_COMMANDS.values():
        aliases = f" ({', '.join(route.aliases)})" if route.aliases else ""
        lines.append(f"  {route.identifier.upper()}{aliases}: {route.description}")
    return tuple(lines)


def presentation_options() -> dict[str, OptionSpec]:
    """Derive shared CLI presentation flags from their typed-record defaults."""
    result: dict[str, OptionSpec] = {}
    for field in fields(PresentationOptions):
        if field.name == "index":
            continue
        default = option_default(field.default)
        kind = (
            OptionValueKind.BOOLEAN
            if type(default) is bool
            else OptionValueKind.INTEGER
        )
        choices: tuple[str, ...] = ()
        if field.name == "format":
            kind = OptionValueKind.CHOICE
            choices = tuple(value.value for value in OutputFormat)
        result[field.name] = OptionSpec(
            default,
            (),
            name=field.name,
            value_kind=kind,
            choices=choices,
            group=OptionGroup.for_field(field.name, OptionGroup.PRESENTATION),
        )
    max_index_bits = next(
        field for field in fields(QueryRequest) if field.name == "max_index_bits"
    )
    result["max_index_bits"] = OptionSpec(
        option_default(max_index_bits.default),
        (),
        name="max_index_bits",
        group=OptionGroup.LIMITS,
    )
    return result


def family_option_groups(spec: FamilySpec) -> dict[str, list[OptionSpec]]:
    """Group the options that the family parser actually accepts."""
    groups: dict[str, list[OptionSpec]] = {group.value: [] for group in OptionGroup}
    for option in (
        *spec.view_options().values(),
        *presentation_options().values(),
        *spec.parser_options().values(),
    ):
        heading = option.group.value
        if option.group is OptionGroup.OBSERVATIONS:
            categories = {
                OBSERVATION_REGISTRY[item].category for item in option.information
            }
            if len(categories) == 1:
                heading = (
                    f"{next(iter(categories)).value.capitalize()} observation options"
                )
        groups.setdefault(heading, []).append(option)
    return groups


def option_argv(name: str, value: object) -> list[str]:
    """Render one canonical family/observer option for reproducible probes."""
    flag = name if name.startswith("--") else "--" + name.replace("_", "-")
    if isinstance(value, bool):
        return [flag] if value else []
    if is_exact_integer_tuple(value):
        return [flag + "=" + ",".join(str(item) for item in value)]
    return [flag, str(value)]


__all__ = [
    "family_listing",
    "family_option_groups",
    "option_argv",
    "presentation_options",
]
