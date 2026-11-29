"""Scalar tropical observations are independent of the writer representation."""

import pytest

from number_compiler.sequences.comma.arithmetic import decimal_sector, sector_tropical


@pytest.mark.parametrize(
    ("value", "expected"),
    [
        (20, {"seam_kind": "next_leading_digit_fork", "headroom": 10, "margin": 7}),
        (200, {"seam_kind": "next_leading_digit_fork", "headroom": 100, "margin": 97}),
        (
            99,
            {
                "seam_kind": "power_of_ten_landmine",
                "headroom": 1,
                "lower_margin": -90,
                "upper_margin": -98,
            },
        ),
    ],
)
def test_scalar_tropical_margins(value: int, expected: dict[str, int | str]) -> None:
    assert sector_tropical(decimal_sector(value)) == expected
