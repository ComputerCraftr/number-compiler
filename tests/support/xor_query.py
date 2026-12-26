"""Shared independent-check controls for native XOR query tests."""


def flipped_first_output(output: object) -> bytes:
    """Change one checked output digit for an adversarial witness."""
    assert type(output) is bytes and output
    return bytes((output[0] ^ 1,)) + output[1:]


def assert_checked_query(
    actual: object, expected: object, packets: list[object], checks: int
) -> None:
    """Require the original answer, one native entry, and three checks."""
    assert actual == expected and len(packets) == 1 and checks == 3
