"""Complete ordered source rows, checked against literal independent digits."""

from typing import cast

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
    assert result["terminal_dispatches"] == (rows if rows < 256 else 0)


def test_complete_product_refuses_before_source_acquisition(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.antihydra import mahler_cf_complete_product as owner

    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("source acquisition on an impossible budget")

    monkeypatch.setattr(owner, "Pow5OrderedBlockSource", forbidden)
    monkeypatch.setattr(owner, "_ordered_parent_tiles", forbidden)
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


@pytest.mark.parametrize("modulus", [5, 25])
def test_parent_tile_reuse_without_source_terminals(
    monkeypatch: pytest.MonkeyPatch, modulus: int
) -> None:
    from number_compiler.sequences.antihydra import mahler_cf_complete_product as owner
    from number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks import (
        Pow5OrderedBlockSource,
    )

    def forbidden(*args: object, **kwargs: object) -> None:
        raise AssertionError("opened target row digits")

    monkeypatch.setattr(Pow5OrderedBlockSource, "row_digits", forbidden)
    ledger = ResourceLedger(max_nodes=10000, max_cache_entries=20000)
    expected, count = literal(256, modulus)
    for portable in (False, True):
        if portable:
            monkeypatch.setattr(owner, "native_continuant_module", lambda: None)
        result = complete_ordered_product(256, modulus, ledger=ledger)
        assert result["matrix"] == expected and result["coefficient_count"] == count
        assert result["terminal_dispatches"] == 0
        work = cast(dict[str, int], result["work"])
        assert work["tile_hits"] > work["compiled_tiles"] > 0
        assert (
            work["leaf_digits"] == 3 * work["compiled_tiles"] + work["leading_digits"]
        )
        budget = work["coefficient_work"]
        assert work["leaf_digits"] < budget < count
        with pytest.raises(BlockContextBudgetExceeded):
            complete_ordered_product(
                256, modulus, ledger=ledger, max_observer_terms=budget - 1
            )
        assert ledger.nodes == ledger.entries == 0


def test_tile_carry_and_width_are_observable() -> None:
    # Same low part, different upper transfer. The next block receives
    # 0 versus 1 even though the local output stays 005.
    assert divmod(5 * 1, 1000) == (0, 5)
    assert divmod(5 * 201, 1000) == (1, 5)
    assert divmod(5 * 201 + 1, 1000) == (1, 6)
    from number_compiler.arithmetic.fields.ordered_matrix import append_decimal_value

    one = (1, 0, 0, 1)
    assert append_decimal_value(5, 1, one) != append_decimal_value(5, 100, one)


@pytest.mark.parametrize("rows", (255, 256, 257, 1024))
def test_ordered_native_key_batches(rows: int, monkeypatch: pytest.MonkeyPatch) -> None:
    values: list[dict[str, object]] = []
    for enabled in ("0", "1"):
        monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_SPATIAL_MACRO", enabled)
        values.append(complete_ordered_product(rows, 25, ledger=ResourceLedger()))
    assert values[0]["matrix"] == values[1]["matrix"] == literal(rows, 25)[0]
    if rows >= 256:
        for result in values:
            work = cast(dict[str, int], result["work"])
            assert work["tile_hits"] > 0 and work["coefficient_work"] < cast(
                int, result["coefficient_count"]
            )
