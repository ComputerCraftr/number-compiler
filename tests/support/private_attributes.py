"""Typed access to private fixtures at deliberate test inspection boundaries."""

from typing import Literal, cast, overload

from number_compiler.arithmetic.contracts.input_validation import is_exact_integer_tuple


def private_test_attribute(owner: object, name: str) -> object:
    """Retain normal descriptor binding when inspecting a private test hook."""
    return cast(object, getattr(owner, name))


def set_private_test_attribute(owner: object, name: str, value: object) -> None:
    """Exercise the owner's normal attribute-assignment checks in a test."""
    setattr(owner, name, value)


@overload
def checked_integer_response(value: object, count: Literal[2]) -> tuple[int, int]: ...


@overload
def checked_integer_response(
    value: object, count: Literal[3]
) -> tuple[int, int, int]: ...


def checked_integer_response(value: object, count: int) -> tuple[int, ...]:
    """Narrow the actual response of an intentionally untyped test hook."""
    assert is_exact_integer_tuple(value) and len(value) == count
    return value
