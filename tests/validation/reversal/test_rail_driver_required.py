"""A window cover alone does not determine its source-driven successor."""

import pytest

from devtools.verification.rail_joint_invariant import FIXTURES, rail_growth
from devtools.verification.rail_overlap import advance_rail_windows
from devtools.verification.rail_scanner import scan_rails_window


@pytest.mark.parametrize(
    "seed,rail,cut,expected_edge,actual_head,free_head",
    [(37, "near", 188, 7, 9, 8), (12, "far", 108, 1, 0, 1)],
)
def test_source_driver_cannot_be_dropped_from_window_action(
    seed: int,
    rail: str,
    cut: int,
    expected_edge: int,
    actual_head: int,
    free_head: int,
) -> None:
    fixture = next(f for f in FIXTURES if (f.seed, f.rail, f.cut) == (seed, rail, cut))
    cuts = tuple(range(cut - 1, cut + fixture.aperture_width))
    scan = scan_rails_window(
        seed,
        fixture.tick,
        fixture.tick + 1,
        cuts,
        max_digit_ops=10_000_000,
        max_trace_bytes=4 * len(cuts),
    )
    rows = scan.near if rail == "near" else scan.far
    aperture = bytes(rows[c][0] for c in range(cut, cut + fixture.aperture_width))
    assert "".join(map(str, aperture)) == fixture.aperture
    assert rows[cut - 1][0] == expected_edge
    assert rows[cut][1] == actual_head
    cover = tuple(frozenset((aperture[i : i + 5],)) for i in range(len(aperture) - 4))
    right = (fixture.tick % 2 == 0) == (rail == "near")
    assert not right
    growth = rail_growth(seed, fixture.tick)
    source_image = advance_rail_windows(cover, expected_edge, right, growth, 512)
    wrong_edge = 0 if seed == 37 else 5
    free_image = advance_rail_windows(cover, wrong_edge, right, growth, 512)
    assert {word[0] for word in source_image[0]} == {actual_head}
    assert {word[0] for word in free_image[0]} == {free_head}
    assert source_image != free_image
