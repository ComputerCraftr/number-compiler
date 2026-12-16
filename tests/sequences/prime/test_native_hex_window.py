"""Physical-zero and source-owner controls for the bounded carry window."""

from collections import Counter
from collections.abc import Callable
from contextlib import closing
from unittest.mock import patch

import pytest

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.prime.balanced_count import load_kernel
from number_compiler.sequences.prime.ordered_hex_carry import PrimeHexCarry
from tests.sequences.prime.support.hexadecimal_oracle import literal_hex_matrix


def _literal(prime: int, histogram: tuple[int, ...]) -> tuple[int, ...]:
    digits = "".join(format(d, "x") * histogram[d] for d in range(1, 16))
    swapped = digits.translate(str.maketrans("1b", "b1"))
    counts = Counter(format(prime * int(swapped, 16), "x"))
    return tuple(counts[format(d, "x")] for d in range(16))


NativeHexWindow = Callable[
    [tuple[int, ...], tuple[int, ...], int], tuple[tuple[int, ...] | None, int, int]
]


@pytest.fixture
def native_hex_window() -> NativeHexWindow:
    kernel = load_kernel()
    if kernel is None or not hasattr(kernel, "hex_window"):
        pytest.skip("optional native window unavailable")
    return kernel.hex_window


@pytest.mark.validation
def test_p17_p257_require_the_physical_zero_lane(
    native_hex_window: NativeHexWindow,
) -> None:
    histogram: tuple[int, ...] = (0, 1) + (0,) * 14
    outputs: list[tuple[tuple[int, ...], tuple[tuple[int, int, int, int], ...]]] = []
    for prime, words in ((17, ("11", "bb")), (257, ("101", "b0b"))):
        assert (format(prime, "x"), format(prime * 11, "x")) == words
        observed, work, bits = native_hex_window((prime,), histogram, 10_000)
        assert observed is not None
        assert observed == _literal(prime, histogram)
        assert (work, bits) == (2, prime.bit_length())
        outputs.append(
            (observed, tuple(literal_hex_matrix(word, 25) for word in words))
        )
    assert outputs[0][0][1:] == outputs[1][0][1:]
    assert outputs[0][0][0] == 0 and outputs[1][0][0] == 1
    assert outputs[0][1] != outputs[1][1]


@pytest.mark.validation
def test_window_composes_exact_widths_and_rejects_bad_factors(
    native_hex_window: NativeHexWindow,
) -> None:
    histogram: tuple[int, ...] = (0, 1) + (0,) * 14
    factors = (17, 257, 61, 241)
    expected_work = expected_bits = 0
    for prime in factors:
        width = sum(histogram)
        expected_work += width + 1
        expected_bits += width * prime.bit_length()
        histogram = _literal(prime, histogram)
    output, work, bits = native_hex_window(factors, (0, 1) + (0,) * 14, 10_000)
    assert (output, work, bits) == (histogram, expected_work, expected_bits)
    assert native_hex_window((17, 257), (0, 1) + (0,) * 14, 2) == (None, 2, 5)
    for bad_factors in ((3,), (True,), (), (7,) * 65):
        with pytest.raises((ValueError, OverflowError, NotImplementedError)):
            native_hex_window(bad_factors, (0, 1) + (0,) * 14, 10_000)


def _source(*, window: bool = False) -> PrimeHexCarry:
    return PrimeHexCarry(
        max_states=131_072,
        max_work=10_000_000,
        max_stages=4096,
        paired=True,
        native_window=window,
    )


class _LiteralWindow:
    def __init__(self, *, inflate: bool = False) -> None:
        self.inflate = inflate

    def hex_window(
        self, factors: tuple[int, ...], histogram: tuple[int, ...], allowance: int
    ) -> tuple[tuple[int, ...] | None, int, int]:
        if self.inflate:
            return None, 0, 0
        work = bits = 0
        for prime in factors:
            width = sum(histogram)
            if work + width + 1 > allowance:
                return None, work, bits
            work += width + 1
            bits += width * prime.bit_length()
            histogram = _literal(prime, histogram)
        return histogram, work, bits


def test_live_dispatch_and_postcomputation_budget_rollback() -> None:
    with patch(
        "number_compiler.sequences.prime.balanced_count.load_kernel",
        return_value=_LiteralWindow(),
    ):
        with closing(_source(window=True)) as candidate, closing(_source()) as baseline:
            assert candidate.read(128) == baseline.read(128)
            assert candidate.native_window_steps == 128
            assert candidate.native_window_batches == 2
    with patch(
        "number_compiler.sequences.prime.balanced_count.load_kernel",
        return_value=_LiteralWindow(inflate=True),
    ):
        with closing(_source(window=True)) as candidate:
            first = candidate.read(0)
            with pytest.raises(ValueError, match="work budget"):
                candidate.read(128)
            assert candidate.read(0) is first
            assert candidate.native_window_batches == candidate.native_window_steps == 0


def test_window_refusal_and_scratch_denial_descend_exactly() -> None:
    class RefusedWindow:
        def hex_window(self, *_args: object) -> None:
            raise NotImplementedError

    with patch(
        "number_compiler.sequences.prime.balanced_count.load_kernel",
        return_value=RefusedWindow(),
    ):
        with closing(_source(window=True)) as candidate, closing(_source()) as baseline:
            assert candidate.read(128) == baseline.read(128)
            assert candidate.native_window_batches == candidate.native_window_steps == 0
    with patch(
        "number_compiler.sequences.prime.balanced_count.load_kernel",
        return_value=_LiteralWindow(),
    ):
        with closing(_source(window=True)) as candidate, closing(_source()) as baseline:
            expected = baseline.read(128)
            reserve = ResourceLedger.reserve
            outer = False

            def deny_extra(
                ledger: ResourceLedger, owner: int, entries: int = 0, nodes: int = 0
            ) -> None:
                nonlocal outer
                if nodes == 64:
                    if outer:
                        raise BlockContextBudgetExceeded("test scratch denial")
                    outer = True
                reserve(ledger, owner, entries=entries, nodes=nodes)

            with patch.object(
                ResourceLedger, "reserve", autospec=True, side_effect=deny_extra
            ):
                assert candidate.read(128) == expected
            assert candidate.native_window_batches == candidate.native_window_steps == 0


def test_live_window_and_exact_portable_fallback() -> None:
    kernel = load_kernel()
    with closing(_source()) as baseline, closing(_source(window=True)) as candidate:
        for index in (0, 128, 511):
            assert candidate.read(index) == baseline.read(index)
        expected_steps = (
            509 if kernel is not None and hasattr(kernel, "hex_window") else 0
        )
        assert candidate.native_window_steps == expected_steps
        assert candidate.native_window_batches == (8 if expected_steps else 0)
    with patch(
        "number_compiler.sequences.prime.balanced_count.load_kernel", return_value=None
    ):
        with closing(_source(window=True)) as candidate, closing(_source()) as baseline:
            assert candidate.read(128) == baseline.read(128)
            assert candidate.native_window_steps == 0


def test_budget_or_final_row_failure_does_not_publish_window() -> None:
    with closing(_source(window=True)) as source:
        first = source.read(0)
        with patch(
            "number_compiler.sequences.prime.ordered_hex_carry._paired_row",
            side_effect=InterruptedError,
        ):
            with pytest.raises(InterruptedError):
                source.read(128)
        assert source.read(0) is first
        assert source.native_window_batches == source.native_window_steps == 0
    with closing(
        PrimeHexCarry(
            max_states=131_072,
            max_work=1,
            max_stages=4096,
            paired=True,
            native_window=True,
        )
    ) as source:
        with pytest.raises(ValueError, match="work budget"):
            source.read(128)
        assert source.native_window_batches == source.native_window_steps == 0


def test_automatic_window_needs_an_unread_prefix_and_an_available_kernel() -> None:
    with (
        patch(
            "number_compiler.sequences.prime.balanced_count.default_on_host",
            return_value=True,
        ),
        patch(
            "number_compiler.sequences.prime.balanced_count.load_kernel",
            return_value=_LiteralWindow(),
        ) as load,
        closing(
            PrimeHexCarry(max_states=131072, max_work=1000000, max_stages=4096)
        ) as owner,
    ):
        previous = owner.read(127)
        load.assert_not_called()
        assert owner.rows_computed == 128
        assert owner.read(127) is previous
        assert owner.read(128).prime == 743
        load.assert_not_called()
        jumped = owner.read(257)
        assert owner.native_window_steps == 128
        assert owner.read(257) is jumped
        assert owner.read(258).carry_updates == 0
        with closing(_source()) as fresh:
            assert jumped == fresh.read(257)
            assert (
                owner.read(258).successor_histogram
                == fresh.read(258).successor_histogram
            )
    with (
        patch(
            "number_compiler.sequences.prime.balanced_count.default_on_host",
            return_value=True,
        ),
        patch(
            "number_compiler.sequences.prime.balanced_count.load_kernel",
            return_value=None,
        ),
        closing(
            PrimeHexCarry(max_states=131072, max_work=1000000, max_stages=4096)
        ) as portable,
    ):
        assert portable.read(128).prime == 743
        assert portable.rows_computed == 129
        assert not portable.histogram_only_steps


@pytest.mark.parametrize("paired", (False, None))
def test_exact_window_work_and_stage_boundaries(paired: bool | None) -> None:
    with (
        patch(
            "number_compiler.sequences.prime.balanced_count.default_on_host",
            return_value=True,
        ),
        patch(
            "number_compiler.sequences.prime.balanced_count.load_kernel",
            return_value=_LiteralWindow(),
        ),
    ):
        for work, stages, cause in (
            (8714, 132, "work"),
            (8715, 131, "stage"),
            (8715, 132, ""),
        ):
            with closing(
                PrimeHexCarry(
                    max_states=131072, max_work=work, max_stages=stages, paired=paired
                )
            ) as owner:
                if cause:
                    with pytest.raises(ValueError, match=f"prime {cause} budget"):
                        owner.read(128)
                    assert not owner.native_window_steps
                else:
                    assert owner.read(128).prime == 743


@pytest.mark.validation
def test_real_window_order_changes_histogram_and_both_receivers(
    native_hex_window: NativeHexWindow,
) -> None:
    from itertools import islice

    from tests.sequences.prime.support.hexadecimal_oracle import (
        literal_hex_products,
        literal_hex_rows,
    )

    _, inlet, _ = next(islice(literal_hex_rows(), 127, None))
    forward, _, _ = native_hex_window((739, 743), inlet, 1000)
    reverse, _, _ = native_hex_window((743, 739), inlet, 1000)
    assert forward is not None and reverse is not None
    assert sum(abs(a - b) for a, b in zip(forward, reverse, strict=True)) == 32
    a = literal_hex_products(751, forward)
    b = literal_hex_products(751, reverse)
    assert all(
        literal_hex_matrix(x, 25) != literal_hex_matrix(y, 25)
        for x, y in zip(a, b, strict=True)
    )
