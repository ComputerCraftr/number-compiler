"""Literal and source-owner checks for the optional histogram receiver."""

import json
from collections import Counter
from contextlib import closing
from random import Random
from unittest.mock import patch

import pytest

from number_compiler.api.cli import main
from number_compiler.sequences.prime.balanced_count import load_kernel
from number_compiler.sequences.prime.ordered_hex_carry import (
    PrimeHexCarry,
    _advance_histogram,  # pyright: ignore[reportPrivateUsage]
)


def test_native_histogram_matches_literal_and_long_runs() -> None:
    kernel = load_kernel()
    if kernel is None:
        pytest.skip("optional native extension is unavailable")
    rng = Random(6141)
    for p in (7, 61, 241, 997, 2_147_483_647):
        for _ in range(40):
            h = tuple(rng.randrange(5) for _ in range(16))
            word = "".join(format(d, "x") * h[d] for d in range(1, 16))
            swapped = word.translate(str.maketrans("1b", "b1"))
            expected: Counter[str] = (
                Counter(format(p * int(swapped, 16), "x")) if swapped else Counter()
            )
            assert kernel.hex_histogram(p, h) == tuple(
                expected[format(i, "x")] for i in range(16)
            )
        huge = (0,) + (10**12,) * 15
        assert kernel.hex_histogram(p, huge) == _advance_histogram(p, huge)


def test_native_histogram_rejects_invalid_packets() -> None:
    kernel = load_kernel()
    if kernel is None:
        pytest.skip("optional native extension is unavailable")
    for factor, hist in (
        (True, (0,) * 16),
        (0, (0,) * 16),
        (7, (0,) * 15),
        (7, (True,) + (0,) * 15),
        (7, (1 << 56,) + (0,) * 15),
    ):
        with pytest.raises((ValueError, OverflowError)):
            kernel.hex_histogram(factor, hist)


def _source(*, native: bool = False) -> PrimeHexCarry:
    return PrimeHexCarry(
        max_states=131_072,
        max_work=10_000_000,
        max_stages=4096,
        paired=True,
        native_histogram=native,
    )


def test_source_continuation_and_portable_fallback() -> None:
    with (
        closing(_source()) as reference,
        closing(_source(native=True)) as candidate,
    ):
        for index in (0, 128, 511):
            assert candidate.read(index) == reference.read(index)
        assert candidate.histogram_only_steps == reference.histogram_only_steps == 509
        assert candidate.native_histogram_steps == (
            509 if load_kernel() is not None else 0
        )


def test_source_budget_refuses_before_native_work() -> None:
    with closing(
        PrimeHexCarry(
            max_states=131_072,
            max_work=1,
            max_stages=4096,
            paired=True,
            native_histogram=True,
        )
    ) as source:
        with pytest.raises(ValueError):
            source.read(128)
        assert source.native_histogram_steps == 0


def test_missing_native_kernel_uses_exact_portable_route() -> None:
    with patch(
        "number_compiler.sequences.prime.balanced_count.load_kernel", return_value=None
    ):
        with closing(_source(native=True)) as candidate:
            with closing(_source()) as reference:
                assert candidate.read(128) == reference.read(128)
                assert candidate.native_histogram_steps == 0


def test_short_source_does_not_load_optional_kernel() -> None:
    with patch("number_compiler.sequences.prime.balanced_count.load_kernel") as load:
        with closing(
            PrimeHexCarry(
                max_states=131_072,
                max_work=1_000_000,
                max_stages=4096,
                paired=True,
                native_histogram=True,
            )
        ) as source:
            assert source.read(14).prime == 61
            assert source.native_histogram_steps == 0
        load.assert_not_called()


def test_cli_opt_in_preserves_ordered_packet(
    capsys: pytest.CaptureFixture[str],
) -> None:
    packets: list[dict[str, object]] = []
    for mode in ("paired", "paired-native"):
        assert (
            main(
                [
                    "prime",
                    "--start",
                    "7",
                    "--nth",
                    "128",
                    "--no-value",
                    "--info",
                    "arithmetic.hex-carry",
                    "--prime-hex-carry-mode",
                    mode,
                    "--format",
                    "json",
                ]
            )
            == 0
        )
        packets.append(
            json.loads(capsys.readouterr().out)["info"]["arithmetic.hex-carry"]
        )
    left, right = packets
    left.pop("mode")
    right.pop("mode")
    right.pop("native_histogram_steps", None)
    assert left == right
