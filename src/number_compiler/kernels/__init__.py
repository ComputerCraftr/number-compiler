"""Lazy admission helpers for optional bounded native actions."""

import os
import platform
import sys
from collections.abc import Callable
from functools import cache, lru_cache
from importlib import import_module
from types import ModuleType
from typing import cast

DecimalEdgeResult = tuple[bytes | None, bytes | None, int, int]
DecimalEdgeKernel = Callable[[bytes, bytes, int, int, int, int], DecimalEdgeResult]
PeriodicSegment = tuple[int, int, int]
PeriodicQuotientTileKernel = Callable[[int, tuple[PeriodicSegment, ...]], int]
REFLECTED_ROOT_MIN_TICKS = 512
REFLECTED_ROOT_X86_MAX_TICKS = 1024


def native_reverse_enabled() -> bool:
    """Return whether the query opted into bounded native reversal actions."""
    return os.environ.get("NUMBER_COMPILER_ENABLE_NATIVE_REVERSE") == "1"


def _optional_module(name: str) -> ModuleType | None:
    return _resolve_optional(import_module, name)


def _resolve_optional(
    loader: Callable[[str], ModuleType], name: str
) -> ModuleType | None:
    try:
        return loader(name)
    except ModuleNotFoundError as error:
        if error.name != name:
            raise
        return None


@lru_cache(maxsize=1)
def _reverse_quotients_for(loader: Callable[[str], ModuleType]) -> ModuleType | None:
    return _resolve_optional(loader, "number_compiler.kernels._reverse_quotients")


def reverse_quotients_module() -> ModuleType | None:
    """Load the shared extension for checked radix and octal actions."""
    return _reverse_quotients_for(import_module)


def octal_word_module() -> ModuleType | None:
    """Load the optional shared octal kernel without a spatial grammar."""
    return reverse_quotients_module()


def reflected_multiply_module() -> ModuleType | None:
    """Load the optional reflected multiplier for a demanded source action."""
    return _optional_module("number_compiler.kernels._reflected_multiply")


def decimal_edge_kernel() -> DecimalEdgeKernel | None:
    """Find the optional numerical transition, without issuing source authority."""
    return cast(
        "DecimalEdgeKernel | None",
        getattr(reflected_multiply_module(), "advance_decimal_edges", None),
    )


def decimal_edge_platform_supported() -> bool:
    """Identify the measured platform for native edge actions."""
    return sys.platform == "darwin" and platform.machine().lower() in (
        "arm64",
        "aarch64",
    )


def reflected_decimal_edge_kernel() -> DecimalEdgeKernel | None:
    """Admit the opt-in native edge transition on supported platforms."""
    linux_x86 = sys.platform == "linux" and platform.machine().lower() in {
        "x86_64",
        "amd64",
    }
    if os.environ.get("NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS") != "1" or not (
        decimal_edge_platform_supported() or linux_x86
    ):
        return None
    return decimal_edge_kernel()


def checked_decimal_edges(
    result: DecimalEdgeResult,
    *,
    extent: int,
    width_limit: int,
    cell_limit: int,
) -> tuple[bytes, bytes, int] | None:
    """Check the numerical response before a receiving owner uses its digits."""
    high, low, width, cells = result
    if type(cells) is not int or not 0 <= cells <= cell_limit:
        raise ValueError("decimal edge response has invalid work")
    if high is None and low is None and type(width) is int and width == 0:
        return None
    if (
        type(high) is not bytes
        or type(low) is not bytes
        or len(high) != len(low)
        or not 1 <= len(high) <= extent
        or type(width) is not int
        or not 2 * len(high) <= width <= width_limit
        or high[0] == 0
        or max(high) > 9
        or max(low) > 9
    ):
        raise ValueError("invalid decimal edge response")
    return high, low, width


@cache
def native_continuant_module() -> ModuleType | None:
    """Load the optional arithmetic extension only for a demanded action."""
    return _optional_module("number_compiler.kernels._cf_continuant")


@cache
def native_collatz_carry_module() -> ModuleType | None:
    """Load the optional scalar carry kernel for an admitted subgroup."""
    return _optional_module("number_compiler.kernels._collatz_carry")


@cache
def native_comma_decimal_module() -> ModuleType | None:
    """Load the optional decimal tile kernel for an explicitly admitted cut."""
    return _optional_module("number_compiler.kernels._comma_decimal")


@cache
def _native_power_quotient_module() -> ModuleType | None:
    return _optional_module("number_compiler.kernels._power_quotient_tile")


def periodic_quotient_tile_kernel() -> PeriodicQuotientTileKernel | None:
    """Find the optional word-RAM leaf for an admitted binary source cut."""
    option = os.environ.get("NUMBER_COMPILER_ENABLE_NATIVE_POWER_QUOTIENT")
    if option is None:
        enabled = sys.platform == "darwin" and platform.machine().lower() in (
            "arm64",
            "aarch64",
        )
    else:
        enabled = option == "1"
    if not enabled:
        return None
    return cast(
        "PeriodicQuotientTileKernel | None",
        getattr(_native_power_quotient_module(), "pack_periodic_segments", None),
    )
