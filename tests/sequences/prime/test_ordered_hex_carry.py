"""Independent physical and ordered-matrix controls for the hexadecimal pair."""

from collections import Counter
from contextlib import closing
from math import isqrt
from unittest.mock import patch

import pytest

from number_compiler.api.cli import main
from number_compiler.sequences.prime import ordered_hex_carry
from number_compiler.sequences.prime.ordered_hex_carry import (
    PrimeHexCarry,
    _lift_powers,  # pyright: ignore[reportPrivateUsage]
    _literal_row,  # pyright: ignore[reportPrivateUsage]
    _numeric_hex_digits,  # pyright: ignore[reportPrivateUsage]
    _paired_row,  # pyright: ignore[reportPrivateUsage]
    _repeat_pair,  # pyright: ignore[reportPrivateUsage]
    carry_run_pair,
)
from tests.sequences.prime.support.hexadecimal_oracle import literal_hex_matrix


def _source(*, max_stages: int = 4096) -> PrimeHexCarry:
    return PrimeHexCarry(
        max_states=131_072, max_work=1_000_000, max_stages=max_stages, paired=True
    )


def test_all_512_authenticated_rows_match_literal_physical_multiplication() -> None:
    value = 2
    multipliers = [
        p for p in range(7, 4096) if all(p % d for d in range(2, isqrt(p) + 1))
    ]
    with closing(_source()) as source:
        for index, prime in enumerate(multipliers[:512]):
            counts = Counter(format(value, "x"))
            word = "".join(digit * counts[digit] for digit in "123456789abcdef")
            swapped = "".join("b" if d == "1" else "1" if d == "b" else d for d in word)
            value = prime * int(swapped, 16)
            expected = (format(prime * int(word, 16), "x"), format(value, "x"))
            row = source.read(index)
            assert row.prime == prime
            assert (row.unswapped, row.swapped) == expected
            packet = row.packet()
            for modulus in (5, 25):
                assert packet[f"matrices_mod{modulus}"] == tuple(
                    literal_hex_matrix(digits, modulus) for digits in expected
                )
            if prime == 61:
                assert expected == ("452a896ed20122c3", "2a72a896eabe122c3")
                assert row.matrices_mod25[1] != literal_hex_matrix(
                    row.swapped[::-1], 25
                )
        assert source.rows_computed == 512
        assert (
            source.input_digits,
            source.carry_updates,
            source.rejected_lift_digits,
        ) == (98197, 24768, 3781)
        assert source.matrix_fragments < source.input_digits
        final_row = source.read(511)
        assert source.read(511) is final_row
        assert source.rows_computed == 512


def test_long_run_composes_before_opening_each_nibble() -> None:
    width = 512
    left, right, fragments = carry_run_pair(61, 1, 11, width, 0, 0)
    assert len(fragments) < 6
    assert fragments[-1][2] > width - 6
    for carry, symbol, side in ((left, "1", 0), (right, "b", 1)):
        body = "".join(format(f[side], "x") * f[2] for f in reversed(fragments))
        assert int(format(carry, "x") + body, 16) == 61 * int(symbol * width, 16)


def test_numeric_literal_source_keeps_ordered_words_and_matrices() -> None:
    value = 2
    multipliers = [
        p for p in range(7, 62) if all(p % d for d in range(2, isqrt(p) + 1))
    ]
    for prime in multipliers:
        original = format(value, "x")
        counts = Counter(original)
        histogram = tuple(counts[format(digit, "x")] for digit in range(16))
        word = "".join(digit * counts[digit] for digit in "123456789abcdef")
        swapped = word.translate(str.maketrans("1b", "b1"))
        expected = (
            format(prime * int(word, 16), "x"),
            format(prime * int(swapped, 16), "x"),
        )
        row = _literal_row(prime, histogram)
        assert (row.unswapped, row.swapped) == expected
        assert row.matrices_mod25 == tuple(
            literal_hex_matrix(digits, 25) for digits in expected
        )
        value = int(expected[1], 16)
    assert expected == ("452a896ed20122c3", "2a72a896eabe122c3")

    # Odd nibble widths and a high terminal carry retain their exact order.
    for prime, histogram in (
        (241, (0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0)),
        (61, (0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)),
    ):
        word = "".join(format(i, "x") * histogram[i] for i in range(1, 16))
        swapped = word.translate(str.maketrans("1b", "b1"))
        expected = tuple(format(prime * int(item, 16), "x") for item in (word, swapped))
        row = _literal_row(prime, histogram)
        assert (row.unswapped, row.swapped) == expected
        assert row.matrices_mod25 == tuple(
            literal_hex_matrix(item, 25) for item in expected
        )
    with pytest.raises(ValueError, match="no nonzero digits"):
        _literal_row(61, (0,) * 16)


def test_packed_hexadecimal_digits_keep_order_and_zero_nibbles() -> None:
    from random import Random

    random = Random(611)
    values = [1, 15, 16, 255, 256, 0x10000001, 0xF000000F]
    values.extend(random.getrandbits(width) | 1 for width in range(1, 513))
    values.append(random.getrandbits(4096) | 1)
    for value in values:
        assert _numeric_hex_digits(value) == tuple(
            int(digit, 16) for digit in format(value, "x")
        )
    for value in (0, -1):
        with pytest.raises(ValueError, match="positive"):
            _numeric_hex_digits(value)


def test_sparse_requests_publish_only_requested_physical_rows() -> None:
    with (
        closing(_source()) as source,
        closing(
            PrimeHexCarry(
                max_states=131_072, max_work=1_000_000, max_stages=4096, paired=False
            )
        ) as direct,
        patch.object(ordered_hex_carry, "_paired_row", wraps=_paired_row) as opened,
    ):
        for index in (0, 128, 511):
            expected, actual = direct.read(index), source.read(index)
            assert (actual.prime, actual.unswapped, actual.swapped) == (
                expected.prime,
                expected.unswapped,
                expected.swapped,
            )
            assert actual.matrices_mod25 == expected.matrices_mod25
            assert source.read(index) is actual
        assert opened.call_count == source.rows_computed == 3
        assert source.histogram_only_steps == 509


def test_failed_projected_endpoint_preserves_previous_row() -> None:
    with closing(_source()) as source:
        first = source.read(0)
        with patch.object(
            ordered_hex_carry, "_paired_row", side_effect=InterruptedError
        ):
            with pytest.raises(InterruptedError):
                source.read(128)
        assert source.read(0) is first
        assert source.rows_computed == 1
        assert source.histogram_only_steps == 0
        assert source.read(128).prime == 743


def test_repeated_ordered_responses_keep_full_hex_digits() -> None:
    for first in range(16):
        for second in range(16):
            for width in (0, 1, 2, 17, 99, 101, 503):
                result = _repeat_pair(first, second, width)
                assert result == tuple(
                    literal_hex_matrix(format(digit, "x") * width, 25)
                    for digit in (first, second)
                )
    _lift_powers.cache_clear()
    _repeat_pair(0, 15, 99)
    _repeat_pair(0, 15, 503)
    assert _lift_powers.cache_info().misses == 1
    assert _lift_powers.cache_info().hits == 1


def test_congruent_inlets_do_not_authorize_the_p241_seam() -> None:
    left, right, low = carry_run_pair(241, 1, 11, 1, 0, 10)
    _, _, upper = carry_run_pair(241, 0, 0, 1, left, right)
    assert low + upper == [(1, 5, 1), (15, 6, 1)]
    assert all((a - b) % 5 for a, b, _ in low + upper)


@pytest.mark.parametrize(
    "arguments",
    [
        (0, 1, 11, 2, 0, 0),
        (61, 16, 11, 2, 0, 0),
        (61, 1, 11, -1, 0, 0),
        (61, 1, 11, 2, 61, 0),
        (61, 1, 11, 2, 0, -1),
        (True, 1, 11, 2, 0, 0),
    ],
)
def test_carry_run_rejects_unissued_inputs(
    arguments: tuple[int, int, int, int, int, int],
) -> None:
    with pytest.raises(ValueError, match="invalid hexadecimal run"):
        carry_run_pair(*arguments)


def test_bounded_source_refuses_unissued_ranks_and_foreign_geometry(
    capsys: pytest.CaptureFixture[str],
) -> None:
    with closing(_source(max_stages=3)) as source:
        with pytest.raises(ValueError, match="stage budget"):
            source.read(0)
        assert source.rows_computed == 0
    assert (
        main(
            [
                "prime",
                "--start",
                "11",
                "--nth",
                "0",
                "--no-value",
                "--info",
                "arithmetic.hex-carry",
            ]
        )
        == 2
    )
    assert "requires --start 7" in capsys.readouterr().err


def test_source_advances_numeric_histograms_without_rendering_rows() -> None:
    with closing(_source()) as source:
        with patch.object(
            ordered_hex_carry, "_render", side_effect=AssertionError("opened text")
        ):
            row = source.read(7)
            assert source.rows_computed == 8
            assert source.read(7) is row
        value = 2
        for prime in (7, 11, 13, 17, 19, 23, 29, 31):
            counts = Counter(format(value, "x"))
            source_word = "".join(digit * counts[digit] for digit in "123456789abcdef")
            swapped = source_word.translate(str.maketrans("1b", "b1"))
            value = prime * int(swapped, 16)
        assert row.swapped == format(value, "x")
        assert row.matrices_mod25[1] == literal_hex_matrix(row.swapped, 25)


def test_cli_renders_only_the_requested_pair(
    capsys: pytest.CaptureFixture[str],
) -> None:
    with patch.object(
        ordered_hex_carry, "_render", wraps=ordered_hex_carry._render
    ) as render:
        assert (
            main(
                [
                    "prime",
                    "--start",
                    "7",
                    "--nth",
                    "14",
                    "--no-value",
                    "--info",
                    "arithmetic.hex-carry",
                    "--prime-hex-carry-mode",
                    "paired",
                    "--format",
                    "json",
                ]
            )
            == 0
        )
    assert render.call_count == 2
    assert '"swapped": "2a72a896eabe122c3"' in capsys.readouterr().out
