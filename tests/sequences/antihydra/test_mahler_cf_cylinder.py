"""Independent rational checks for the finite powers-of-five CF cylinder."""

from collections.abc import Callable, Iterator
from fractions import Fraction
from itertools import product
from typing import cast

import pytest

from number_compiler.arithmetic.automata.carry_spacetime_trace import Pow5SpatialTrace
from number_compiler.arithmetic.fields.ordered_matrix import Matrix2
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.antihydra import (
    mahler_continued_fraction_cylinder as cylinder,
)
from number_compiler.sequences.antihydra.mahler_cf_fractional_path import FractionalPath
from number_compiler.sequences.antihydra.mahler_continued_fraction_cylinder import (
    continued_fraction_cylinder,
)
from number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks import (
    Pow5OrderedBlock,
    Pow5OrderedBlockSource,
)
from tests.sequences.antihydra.test_mahler_continued_fraction import literal_matrix
from tests.support.private_attributes import private_test_attribute


def literal_forces(
    matrix: tuple[tuple[int, int], tuple[int, int]], horizon: int
) -> bool:
    (q, previous_q), (p, previous_p) = matrix
    left_num, left_den = p, q
    right_num, right_den = p + previous_p, q + previous_q
    if left_num * right_den > right_num * left_den:
        left_num, right_num = right_num, left_num
        left_den, right_den = right_den, left_den
    for _ in range(horizon):
        if not (
            0 <= left_num
            and left_num * right_den < right_num * left_den
            and 2 * right_num <= right_den
        ):
            return False
        if 3 * right_num <= right_den:
            left_num, right_num = 3 * left_num, 3 * right_num
        elif 3 * left_num >= left_den:
            left_num, right_num = 3 * left_num - left_den, 3 * right_num - right_den
        else:
            return False
        left_den, right_den = 2 * left_den, 2 * right_den
    return (
        0 <= left_num
        and left_num * right_den < right_num * left_den
        and 2 * right_num <= right_den
    )


def test_literal_forces_matches_fraction_reference() -> None:
    for width in range(1, 5):
        for digits in product(range(3), repeat=width):
            matrix = literal_matrix(list(digits))
            (q, previous_q), (p, previous_p) = matrix
            for horizon in (0, 1, 2, 5, 12):
                left, right = sorted(
                    (Fraction(p, q), Fraction(p + previous_p, q + previous_q))
                )
                for _ in range(horizon):
                    if not 0 <= left < right <= Fraction(1, 2):
                        break
                    if right <= Fraction(1, 3):
                        left, right = 3 * left / 2, 3 * right / 2
                    elif left >= Fraction(1, 3):
                        left, right = (3 * left - 1) / 2, (3 * right - 1) / 2
                    else:
                        break
                else:
                    assert literal_forces(matrix, horizon) == (
                        0 <= left < right <= Fraction(1, 2)
                    )
                    continue
                assert not literal_forces(matrix, horizon)


def literal_cylinder(
    horizon: int, budget: int
) -> tuple[int, tuple[tuple[int, int], tuple[int, int]]]:
    """Find the earliest decisive literal prefix using nested cylinders.

    Appending positive CF coefficients narrows the cylinder. Once its entire
    interval follows the requested path, every nested cylinder does too.
    Exponential search bounds the first success; binary search finds it exactly.
    """
    digits: list[int] = []
    exponent = 1
    row: Iterator[str] = iter(())

    def matrix_at(length: int) -> tuple[tuple[int, int], tuple[int, int]]:
        nonlocal exponent, row
        while len(digits) < length:
            char = next(row, None)
            if char is None:
                row = iter(str(int.__pow__(5, exponent)))
                exponent += 1
                char = next(row)
            digits.append(int(char))
        return literal_matrix(digits[:length])

    if budget <= 0:
        raise AssertionError("literal fixture exhausted")
    lower, upper = 0, 1
    while True:
        matrix = matrix_at(upper)
        if literal_forces(matrix, horizon):
            break
        if upper == budget:
            raise AssertionError("literal fixture exhausted")
        lower, upper = upper, min(budget, upper * 2)
    while upper > lower + 1:
        middle = (lower + upper) // 2
        candidate = matrix_at(middle)
        if literal_forces(candidate, horizon):
            upper, matrix = middle, candidate
        else:
            lower = middle
    return upper, matrix


@pytest.mark.parametrize("horizon", (0, 1, 3, 10, 20, 32, 64, 96, 128, 256, 512))
def test_cylinder_uses_the_first_decisive_physical_prefix(horizon: int) -> None:
    expected_count, expected_matrix = literal_cylinder(horizon, 500)
    result = continued_fraction_cylinder(horizon, 500, ledger=ResourceLedger())
    assert result["status"] == "available"
    assert result["coefficient_count"] == expected_count
    assert result["matrix"] == expected_matrix
    assert result["horizon"] == horizon
    (q, previous_q), (p, previous_p) = expected_matrix
    low, high = sorted((Fraction(p, q), Fraction(p + previous_p, q + previous_q)))
    assert result["fraction_lower"] == {
        "numerator": low.numerator,
        "denominator": low.denominator,
    }
    assert result["fraction_upper"] == {
        "numerator": high.numerator,
        "denominator": high.denominator,
    }


def test_cylinder_returns_unknown_when_budget_exhausted() -> None:
    ledger = ResourceLedger()
    result = continued_fraction_cylinder(100, 1, ledger=ledger)
    assert result["status"] == "unknown"
    assert result["coefficient_count"] == 1
    assert ledger.nodes == 0


@pytest.mark.parametrize(("max_nodes", "already_used"), [(512, 0), (10000, 1)])
def test_tight_remaining_budget_keeps_pointed_source(
    max_nodes: int, already_used: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    def eager_block(
        _source: Pow5OrderedBlockSource, _rows: int, _limit: int
    ) -> Pow5OrderedBlock:
        pytest.fail("packed lookahead must follow capacity admission")

    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_RECIPROCAL", "1")
    monkeypatch.setattr(Pow5OrderedBlockSource, "next_block", eager_block)
    ledger = ResourceLedger(max_nodes=max_nodes)
    owner = ledger.register("test live owner", "cf test")
    ledger.reserve(owner, nodes=already_used)
    result = continued_fraction_cylinder(128, 64, ledger=ledger)
    count, matrix = literal_cylinder(128, 64)
    assert result["coefficient_count"] == count
    assert result["matrix"] == matrix
    assert ledger.nodes == already_used
    assert ledger.entries == 0


def test_full_horizon_cylinder_is_decisive_at_exactly_its_last_coefficient(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    blocks: list[Pow5OrderedBlock] = []
    refined_blocks: list[Pow5OrderedBlock] = []
    compared_counts: list[int] = []
    next_block = Pow5OrderedBlockSource.next_block
    segment = Pow5OrderedBlock.segment
    prepare = cast(
        Callable[[Matrix2, FractionalPath], Callable[[Matrix2, int], bool]],
        private_test_attribute(cylinder, "_prepared_prefix_contains"),
    )

    def issued(
        source: Pow5OrderedBlockSource, max_rows: int, max_coefficients: int
    ) -> Pow5OrderedBlock:
        result = next_block(source, max_rows, max_coefficients)
        blocks.append(result)
        return result

    def refined(block: Pow5OrderedBlock, start: int, length: int) -> Matrix2:
        assert 0 < length < block.coefficient_count
        refined_blocks.append(block)
        return segment(block, start, length)

    def checked(
        prefix: Matrix2, action: FractionalPath
    ) -> Callable[[Matrix2, int], bool]:
        prepared = prepare(prefix, action)

        def compare(tail: Matrix2, count: int) -> bool:
            q, r, p, s = prefix.multiply(tail).entries
            low, high = sorted((Fraction(p, q), Fraction(p + s, q + r)))
            result = prepared(tail, count)
            assert result == action.contains(low, high)
            compared_counts.append(count)
            return result

        return compare

    monkeypatch.setattr(Pow5OrderedBlockSource, "next_block", issued)
    monkeypatch.setattr(Pow5OrderedBlock, "segment", refined)
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_PREPARED_PREFIX", "1")
    monkeypatch.setattr(cylinder, "_prepared_prefix_contains", checked)
    ledger = ResourceLedger(max_nodes=10_000)
    result = continued_fraction_cylinder(4096, 20000, ledger=ledger)
    assert result["status"] == "available"
    assert len(blocks) < 39
    assert refined_blocks and all(block is blocks[-1] for block in refined_blocks)
    assert {count % 2 for count in compared_counts} == {0, 1}
    count = result["coefficient_count"]
    assert isinstance(count, int) and count == 540
    digits: list[int] = []
    exponent = 1
    while len(digits) < count:
        digits.extend(int(char) for char in str(int.__pow__(5, exponent)))
        exponent += 1
    expected = literal_matrix(digits[:count])
    assert result["matrix"] == expected
    assert literal_forces(expected, 4096)
    assert not literal_forces(literal_matrix(digits[: count - 1]), 4096)
    assert ledger.nodes == ledger.entries == 0


def test_full_horizon_consumes_spatial_children_and_compact_word(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    issued: list[tuple[int, int]] = []
    action = Pow5SpatialTrace.issue

    def watch(
        trace: Pow5SpatialTrace, packed: int, width: int, span: int
    ) -> tuple[tuple[int, int], ...]:
        issued.append((width, span))
        return action(trace, packed, width, span)

    def forbidden(*_args: object, **_kwargs: object) -> None:
        pytest.fail("a spatial cylinder must fold its issued ordered coefficients")

    monkeypatch.setattr(Pow5SpatialTrace, "issue", watch)
    monkeypatch.setattr(Pow5OrderedBlockSource, "_geometric_rows", forbidden)
    monkeypatch.setattr(
        "number_compiler.arithmetic.automata.ledgered_slp.LedgerSLPArena.terminal",
        forbidden,
    )
    ledger = ResourceLedger(max_nodes=10_000)
    found = continued_fraction_cylinder(4096, 20_000, ledger=ledger)
    assert found["status"] == "available"
    assert found["coefficient_count"] == 540
    assert any(width + span > 16 and span > 1 for width, span in issued)
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize(
    ("horizon", "uses_spatial"),
    [(0, False), (63, False), (64, False), (65, False), (128, False), (256, True)],
)
def test_short_horizon_spatial_admission(
    horizon: int, uses_spatial: bool, monkeypatch: pytest.MonkeyPatch
) -> None:
    issued = 0
    action = Pow5SpatialTrace.issue

    def watch(
        trace: Pow5SpatialTrace, packed: int, width: int, span: int
    ) -> tuple[tuple[int, int], ...]:
        nonlocal issued
        issued += 1
        return action(trace, packed, width, span)

    monkeypatch.setattr(Pow5SpatialTrace, "issue", watch)
    ledger = ResourceLedger(max_nodes=10_000)
    result = continued_fraction_cylinder(horizon, 64, ledger=ledger)
    count, matrix = literal_cylinder(horizon, 64)
    assert result["status"] == "available"
    assert result["coefficient_count"] == count
    assert result["matrix"] == matrix
    assert bool(issued) is uses_spatial
    assert ledger.nodes == ledger.entries == 0


def test_full_horizon_uses_reciprocal_source_without_spatial_rows(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden(*_args: object, **_kwargs: object) -> None:
        pytest.fail("reciprocal source must not construct spatial rows")

    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_RECIPROCAL", "1")
    monkeypatch.setattr(Pow5SpatialTrace, "__init__", forbidden)
    ledger = ResourceLedger(max_nodes=10_000)
    result = continued_fraction_cylinder(4096, 20_000, ledger=ledger)
    assert result["status"] == "available"
    assert result["coefficient_count"] == 540
    digits = "".join(str(5**n) for n in range(1, 50))[:540]
    assert result["matrix"] == literal_matrix([int(d) for d in digits])
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("horizon", (0, 1, 3, 10, 20, 32, 64, 96, 128, 256, 512, 4096))
def test_literal_cylinder_finds_first_decisive_ordered_prefix(horizon: int) -> None:
    count, matrix = literal_cylinder(horizon, 20000)
    digits: list[int] = []
    exponent = 1
    while len(digits) < count:
        digits.extend(int(char) for char in str(int.__pow__(5, exponent)))
        exponent += 1
    digits = digits[:count]
    assert matrix == literal_matrix(digits)
    assert literal_forces(matrix, horizon)
    if count > 1:
        assert not literal_forces(literal_matrix(digits[:-1]), horizon)
    if horizon == 4096:
        assert count == 540
        assert 0 in digits
    with pytest.raises(AssertionError, match="literal fixture exhausted"):
        literal_cylinder(horizon, count - 1)


def test_literal_cylinder_exhausts_when_no_prefix_is_decisive(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setitem(globals(), "literal_forces", lambda _matrix, _horizon: False)
    with pytest.raises(AssertionError, match="literal fixture exhausted"):
        literal_cylinder(10, 64)


def test_literal_cylinder_limits_independent_decisive_checks(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    original = literal_forces
    checks = 0

    def counted(matrix: tuple[tuple[int, int], tuple[int, int]], horizon: int) -> bool:
        nonlocal checks
        checks += 1
        return original(matrix, horizon)

    monkeypatch.setitem(globals(), "literal_forces", counted)
    count, _ = literal_cylinder(4096, 20000)
    assert count == 540
    assert checks <= 21
