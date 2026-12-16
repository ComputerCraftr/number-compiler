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


