"""Complete ordered source rows, checked against literal independent digits."""

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.antihydra.mahler_cf_complete_product import (
    complete_ordered_product,
)


def literal(rows: int, modulus: int) -> tuple[tuple[int, int, int, int], int]:
    a, b, c, d = 1, 0, 0, 1
    value = 1
    count = 0
    for _ in range(rows):
        value *= 5
        word = str(value)
        count += len(word)
        for symbol in word:
            digit = int(symbol) + 1
            a, b, c, d = (a * digit + b) % modulus, a, (c * digit + d) % modulus, c
    return (a, b, c, d), count


@pytest.mark.parametrize("modulus", (5, 25))
@pytest.mark.parametrize("rows", (0, 1, 7, 32, 256))
def test_complete_product_against_literal(rows: int, modulus: int) -> None:
    result = complete_ordered_product(rows, modulus, ledger=ResourceLedger())
    matrix, digits = literal(rows, modulus)
    assert result["matrix"] == matrix
    assert result["coefficient_count"] == digits
    assert result["terminal_dispatches"] == rows


def test_complete_product_refuses_before_source_acquisition(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.antihydra import mahler_cf_complete_product as owner

    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("source acquisition on an impossible budget")

    monkeypatch.setattr(owner, "Pow5OrderedBlockSource", forbidden)
    with pytest.raises(BlockContextBudgetExceeded):
        complete_ordered_product(4096, 5, ledger=ResourceLedger())
    with pytest.raises(BlockContextBudgetExceeded):
        complete_ordered_product(100, 5, ledger=ResourceLedger(), max_observer_terms=1)


def test_complete_product_1024_against_literal() -> None:
    matrix, digits = literal(1024, 5)
    result = complete_ordered_product(1024, 5, ledger=ResourceLedger())
    assert (result["matrix"], result["coefficient_count"]) == (matrix, digits)


def test_complete_product_4096_literal_reference() -> None:
    assert literal(4096, 5) == ((1, 2, 4, 4), 5_866_864)
    with pytest.raises(BlockContextBudgetExceeded):
        complete_ordered_product(4096, 5, ledger=ResourceLedger())
