"""Lazy admission helpers for optional bounded native actions."""

import os
from functools import cache
from importlib import import_module
from types import ModuleType


def native_reverse_enabled() -> bool:
    """Return whether the query opted into bounded native reversal actions."""
    return os.environ.get("NUMBER_COMPILER_ENABLE_NATIVE_REVERSE") == "1"


def _optional_module(name: str) -> ModuleType | None:
    try:
        return import_module(name)
    except ModuleNotFoundError as error:
        if error.name != name:
            raise
        return None


def reflected_multiply_module() -> ModuleType | None:
    """Load the optional reflected multiplier for a demanded source action."""
    return _optional_module("number_compiler.kernels._reflected_multiply")


@cache
def native_continuant_module() -> ModuleType | None:
    """Load the optional arithmetic extension only for a demanded action."""
    return _optional_module("number_compiler.kernels._cf_continuant")


@cache
def native_collatz_carry_module() -> ModuleType | None:
    """Load the optional scalar carry kernel for an admitted subgroup."""
    return _optional_module("number_compiler.kernels._collatz_carry")
