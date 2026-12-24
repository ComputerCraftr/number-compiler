"""The scalar action keeps one identity and does not load ledger owners."""

from number_compiler.arithmetic.fields import consumer_pullback, prefix_safety


def test_prefix_safety_is_reexported_without_duplicate_identity() -> None:
    assert consumer_pullback.PrefixSafety is prefix_safety.PrefixSafety
    assert (
        consumer_pullback.compose_prefix_safety_values
        is prefix_safety.compose_prefix_safety_values
    )
    assert prefix_safety.PrefixSafety(-1, -1).first_failing_copy(3, 5) == 3
