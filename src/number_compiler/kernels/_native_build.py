"""Native wheel policy shared by the build and wheel verifier."""

import os
import sys
import sysconfig
from typing import Final

CXX_STANDARD: Final = "-std=c++20"

EXTENSION_FLAGS: Final = {
    "_reverse_quotients": "NUMBER_COMPILER_BUILD_NATIVE_REVERSE",
    "_reflected_multiply": "NUMBER_COMPILER_BUILD_REFLECTED_MULTIPLY",
    "_cf_continuant": "NUMBER_COMPILER_BUILD_CF_CONTINUANT",
    "_collatz_carry": "NUMBER_COMPILER_BUILD_COLLATZ_CARRY",
    "_prime_count": "NUMBER_COMPILER_BUILD_NATIVE_PRIME",
    "_comma_decimal": "NUMBER_COMPILER_BUILD_NATIVE_COMMA",
    "_power_quotient_tile": "NUMBER_COMPILER_BUILD_NATIVE_POWER_QUOTIENT",
}
_MAC_ARM64_DEFAULTS = frozenset(
    {"_reverse_quotients", "_reflected_multiply", "_cf_continuant"}
)


def requested_extensions() -> tuple[str, ...]:
    """Select measured wheel capabilities, with explicit build overrides."""
    mac_arm64 = (
        sys.implementation.name == "cpython"
        and sys.platform == "darwin"
        and sysconfig.get_platform().endswith("-arm64")
    )
    return tuple(
        name
        for name, flag in EXTENSION_FLAGS.items()
        if os.environ.get(
            flag, "1" if mac_arm64 and name in _MAC_ARM64_DEFAULTS else "0"
        )
        == "1"
    )
