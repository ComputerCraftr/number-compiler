"""Shared validation for observation selections."""

from number_compiler.api.observation_types import ObservationId
from number_compiler.arithmetic.contracts.input_validation import require_integer


def validate_info_names(info: tuple[ObservationId, ...]) -> None:
    if type(info) is not tuple or any(type(name) is not ObservationId for name in info):
        raise TypeError("information names must be an immutable ObservationId tuple")


def validate_normalized_residue(steps: int, bits: int) -> None:
    require_integer(steps, "--arithmetic-normalized-steps", 0)
    require_integer(bits, "--arithmetic-normalized-bits", 1, 4096)
    if steps.bit_length() > 4097:
        raise ValueError("normalized steps exceed the 4097-bit coordinate budget")


def validate_coefficient_modulus(value: int, *, minimum: int) -> int:
    """Check a coefficient modulus with the owning family's lower bound."""
    modulus = require_integer(value, "--modulus", minimum)
    if modulus.bit_length() > 4096:
        raise ValueError("coefficient modulus exceeds bit budget")
    return modulus


def validate_cylinder_width(value: int, label: str, *, minimum: int = 1) -> None:
    """Check the bounded width of an admitted cylinder observation."""
    require_integer(value, label, minimum, 256)


def validate_cylinder_signs(*values: int, message: str) -> None:
    """Check signs already admitted as exact integers by their owners."""
    if any(value not in (-1, 1) for value in values):
        raise ValueError(message)
