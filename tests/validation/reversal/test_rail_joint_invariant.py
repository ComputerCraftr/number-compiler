"""Finite source-linked screens; these do not establish unbounded closure."""

import os

import pytest

from devtools.verification.rail_joint_invariant import (
    DEEP_FIXTURES,
    FIXTURES,
    PHYSICAL_FIXTURES,
    Fixture,
    check,
    scan_fixture,
)

pytestmark = pytest.mark.validation


@pytest.mark.parametrize(
    "fixture",
    (*FIXTURES, *PHYSICAL_FIXTURES),
    ids=lambda f: f"{f.seed}-{f.rail}-{f.cut}",
)
def test_literal_joint_fixture(fixture: Fixture) -> None:
    scan = scan_fixture(fixture)
    assert check(fixture, scan, fixture.aperture_width) == {
        "nodes": fixture.nodes,
        "edges": fixture.edges,
        "feedback": fixture.feedback,
    }
    failure = "ambiguous output|prefix mismatch"
    if fixture.negative_witness is not None:
        tick, actual, expected = fixture.negative_witness
        failure = f"tick {tick}: {actual} vs {expected}"
    with pytest.raises(ValueError, match=failure):
        check(fixture, scan, fixture.aperture_width - 1)
    with pytest.raises(ValueError, match="graph node budget"):
        check(fixture, scan, fixture.aperture_width, max_nodes=1)


def test_new_small_joint_fixtures() -> None:
    from devtools.verification.rail_joint_invariant import NEW_FIXTURES

    for fixture in NEW_FIXTURES:
        scan = scan_fixture(fixture)
        assert check(fixture, scan, fixture.aperture_width) == {
            "nodes": fixture.nodes,
            "edges": fixture.edges,
            "feedback": fixture.feedback,
        }
        assert fixture.negative_witness is not None
        tick, actual, expected = fixture.negative_witness
        with pytest.raises(ValueError, match=f"tick {tick}: {actual} vs {expected}"):
            check(fixture, scan, fixture.aperture_width - 1)


def test_short_transfer_frequency_negative() -> None:
    from devtools.verification.rail_transfer_screen import frequency_screen

    assert frequency_screen(max_digit_ops=20_000_000, max_trace_bytes=10_000) == {
        (151, 157): (44, 49),
        (152, 158): (116, 108),
    }


@pytest.mark.exhaustive
@pytest.mark.explicit_exhaustive
@pytest.mark.skipif(
    os.getenv("NC_DEEP_RAIL_CHECKS") != "1", reason="explicit expensive replay"
)
def test_deep_transfer_shift_negatives() -> None:
    from devtools.verification.rail_transfer_screen import PAIRS, deep_shift_screen

    result = deep_shift_screen(max_digit_ops=800_000_000, max_trace_bytes=100_000)
    assert result == {pair: None for pair in PAIRS}


@pytest.mark.exhaustive
@pytest.mark.explicit_exhaustive
@pytest.mark.skipif(
    os.getenv("NC_DEEP_RAIL_CHECKS") != "1", reason="explicit expensive replay"
)
@pytest.mark.parametrize(
    "fixture", DEEP_FIXTURES, ids=lambda f: f"{f.seed}-{f.rail}-{f.cut}"
)
def test_deep_joint_fixtures(fixture: Fixture) -> None:
    scan = scan_fixture(fixture, max_digit_ops=800_000_000, max_trace_bytes=250_000_000)
    assert check(fixture, scan, fixture.aperture_width) == {
        "nodes": fixture.nodes,
        "edges": fixture.edges,
        "feedback": fixture.feedback,
    }
    assert fixture.negative_witness is not None
    tick, actual, expected = fixture.negative_witness
    with pytest.raises(ValueError, match=f"tick {tick}: {actual} vs {expected}"):
        check(fixture, scan, fixture.aperture_width - 1)


@pytest.mark.validation
@pytest.mark.parametrize(
    "fixture,span",
    [
        (f, n)
        for f, n in zip(
            (*PHYSICAL_FIXTURES, *FIXTURES), (4, 4, 3, 4, 5, 3, 5, 4), strict=True
        )
    ],
)
def test_overlapping_windows_cover_return(fixture: Fixture, span: int) -> None:
    from devtools.verification.rail_overlap import check_overlap

    scan = scan_fixture(fixture)
    size, peak = check_overlap(fixture, scan, span)
    assert size >= fixture.aperture_width - span + 1
    if (fixture.seed, fixture.cut) == (97, 400):
        assert size == 38
    if (fixture.seed, fixture.cut) == (196, 152):
        assert size == 50
    assert 1 < peak <= 512
    with pytest.raises(ValueError, match="overlap bucket budget"):
        check_overlap(fixture, scan, span, max_bucket=1)
    with pytest.raises(ValueError, match="split readout"):
        check_overlap(fixture, scan, 1)
