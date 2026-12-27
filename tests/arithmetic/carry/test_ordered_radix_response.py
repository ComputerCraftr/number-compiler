"""The shared local radix response owns no source or exterior authority."""

from itertools import product

import pytest

from number_compiler.arithmetic.carry.ordered_radix_response import OrderedRadixResponse
from number_compiler.sequences.double_reverse.parent_relative_rails import (
    relative_cell_with_carry,
)


@pytest.mark.parametrize(
    "radix,multiplier", [(6, 2), (6, 3), (10, 2), (10, 5), (14, 2)]
)
def test_all_local_triples_and_ordered_outputs(radix: int, multiplier: int) -> None:
    action = OrderedRadixResponse(radix, multiplier)
    assert action.carries == tuple(
        digit // (radix // multiplier) for digit in range(radix)
    )
    for left, middle, right in product(range(radix), repeat=3):
        first = multiplier * middle % radix + multiplier * left // radix
        second = multiplier * right % radix + multiplier * middle // radix
        expected = multiplier * first % radix + multiplier * second // radix
        assert action.open_window(bytes((left, middle, right))) == bytearray(
            (expected,)
        )
        if (radix, multiplier) == (10, 2):
            assert expected == relative_cell_with_carry(right, middle, int(left >= 5))
    window = bytes((0, radix - 1, 1, 0, radix - 1))
    assert action.open_window(window) == bytearray(
        action.open_window(window[index : index + 3])[0] for index in range(3)
    )


@pytest.mark.parametrize(
    "radix,multiplier", [(True, 2), (6, True), (6, 4), (1, 1), (257, 1)]
)
def test_invalid_action_domain(radix: int, multiplier: int) -> None:
    with pytest.raises((TypeError, ValueError)):
        OrderedRadixResponse(radix, multiplier)


def test_invalid_open_windows_are_refused() -> None:
    action = OrderedRadixResponse(6, 2)
    with pytest.raises(TypeError):
        action.open_window((1, 2, 3))  # type: ignore[arg-type]
    with pytest.raises(ValueError, match="at least three"):
        action.open_window(b"\x01\x02")
    with pytest.raises(ValueError, match="invalid digit"):
        action.open_window(b"\x01\x02\x06")


@pytest.mark.parametrize(
    "radix,multiplier", ((6, 2), (6, 3), (10, 2), (10, 5), (14, 2))
)
@pytest.mark.parametrize("leading", (0, 1, 2, 3, 93, 128))
@pytest.mark.parametrize("mutable", (False, True))
def test_ordered_zero_prefix_keeps_exact_boundary(
    radix: int, multiplier: int, leading: int, mutable: bool
) -> None:
    action = OrderedRadixResponse(radix, multiplier)
    tail = bytes((1, min(7, radix - 1), min(6, radix - 1), 0, radix - 1))
    original = bytes(leading) + tail
    source = bytearray(original) if mutable else original
    expected = bytearray()
    for left, middle, right in zip(original, original[1:], original[2:], strict=False):
        first = multiplier * middle % radix + multiplier * left // radix
        second = multiplier * right % radix + multiplier * middle // radix
        expected.append((multiplier * first + multiplier * second // radix) % radix)
    assert action.open_window(source) == expected
    assert bytes(source) == original


def test_nonzero_mixed_halo_retains_all_cropped_rows() -> None:
    source = bytes(93) + bytes((1, 7, 6))
    action = OrderedRadixResponse(10, 5)
    for _ in range(32):
        expected = bytearray()
        for left, middle, right in zip(source, source[1:], source[2:], strict=False):
            first = 5 * middle % 10 + 5 * left // 10
            second = 5 * right % 10 + 5 * middle // 10
            expected.append((5 * first + 5 * second // 10) % 10)
        source = bytes(action.open_window(source))
        assert source == expected
    assert len(source) == 32


def test_zero_prefix_does_not_hide_invalid_boundary_digit() -> None:
    action = OrderedRadixResponse(10, 5)
    with pytest.raises(ValueError, match="invalid digit"):
        action.open_window(bytes(93) + bytes((1, 10, 6)))
    with pytest.raises(ValueError, match="invalid digit"):
        action.open_window(bytearray(bytes(93) + bytes((1, 7, 255))))


def test_real_query_supplies_exact_nonzero_mixed_halo(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.fields.certified_pi import PiOffset
    from number_compiler.sequences.double_reverse.radix_window import root_even_band

    monkeypatch.delenv(
        "NUMBER_COMPILER_EXPERIMENTAL_CERTIFIED_RADIX_WINDOW", raising=False
    )
    monkeypatch.delenv("NUMBER_COMPILER_EXPERIMENTAL_OPEN_H", raising=False)
    original = OrderedRadixResponse.open_window
    seen: list[bytes] = []

    def tracked(self: OrderedRadixResponse, digits: bytes | bytearray) -> bytearray:
        seen.append(bytes(digits))
        return original(self, digits)

    monkeypatch.setattr(OrderedRadixResponse, "open_window", tracked)
    result = root_even_band(
        PiOffset(173),
        2,
        -94,
        94,
        max_steps=64,
        max_state_bits=4096,
        max_work=200_000,
        radix=10,
        multiplier=5,
    )
    assert seen == [bytes(93) + bytes((1, 7, 6))]
    assert result == (0,) * 91 + (2, 7, 6)


@pytest.mark.parametrize(
    "radix,multiplier", ((6, 2), (6, 3), (10, 2), (10, 5), (14, 2))
)
@pytest.mark.parametrize("leading", (0, 1, 2, 3, 45, 93, 96))
def test_multi_row_zero_extent_matches_each_complete_row(
    radix: int, multiplier: int, leading: int
) -> None:
    action = OrderedRadixResponse(radix, multiplier)
    width, pairs = 96, 32
    tail = bytes((1 + i * 3) % radix for i in range(width - leading))
    source = bytearray(bytes(leading) + tail)
    before = bytes(source)
    literal = bytearray(source)
    for _ in range(pairs):
        literal = action.open_window(literal)
    work = pairs * (width - pairs - 1)
    assert action.open_window_steps(source, pairs, max_work=work) == literal
    assert bytes(source) == before
    assert len(literal) == width - 2 * pairs


def test_multi_row_mixed_halo_does_not_materialize_intermediate_prefixes(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    action = OrderedRadixResponse(10, 5)
    source = bytearray(bytes(93) + bytes((1, 7, 6)))
    original = OrderedRadixResponse.open_window
    widths: list[int] = []

    def tracked(self: OrderedRadixResponse, digits: bytes | bytearray) -> bytearray:
        widths.append(len(digits))
        return original(self, digits)

    monkeypatch.setattr(OrderedRadixResponse, "open_window", tracked)
    result = action.open_window_steps(source, 32, max_work=32 * 63)
    assert result == bytearray(32)
    assert widths == [5, 5, 4, 4]
    assert bytes(source) == bytes(93) + bytes((1, 7, 6))


def test_multi_row_zero_absorption_preserves_full_preflight() -> None:
    from number_compiler.arithmetic.contracts.block_effect import (
        BlockContextBudgetExceeded,
    )

    action = OrderedRadixResponse(10, 5)
    with pytest.raises(BlockContextBudgetExceeded):
        action.open_window_steps(bytes(96), 32, max_work=32 * 63 - 1)
    assert action.open_window_steps(bytes(96), 32, max_work=32 * 63) == bytearray(32)


def test_multi_row_preflight_precedes_any_stencil_work(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.contracts.block_effect import (
        BlockContextBudgetExceeded,
    )

    action = OrderedRadixResponse(10, 5)
    source = bytes(93) + bytes((1, 7, 6))

    def forbidden(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("unfunded H stencil was entered")

    monkeypatch.setattr(OrderedRadixResponse, "open_window", forbidden)
    with pytest.raises(BlockContextBudgetExceeded):
        action.open_window_steps(source, 32, max_work=32 * 63 - 1)
    with pytest.raises(ValueError, match="complete causal halo"):
        action.open_window_steps(source, 48, max_work=1_000_000)
    with pytest.raises(ValueError, match="pair count"):
        action.open_window_steps(source, True, max_work=1_000_000)
    with pytest.raises(ValueError, match="invalid digit"):
        action.open_window_steps(bytes(93) + bytes((1, 10, 6)), 32, max_work=32 * 63)
