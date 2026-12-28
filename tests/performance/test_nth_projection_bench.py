import pytest

from devtools.benchmarks.nth_projection_probe import MAX_DOUBLING_RATIO, run_probe

pytestmark = pytest.mark.serial


@pytest.mark.validation  # Maintained cross-family execution-scaling benchmark.
def test_nth_projection_work_stays_well_below_quadratic_doubling(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.power_numbers import certificate

    def forbidden_certificate(*_args: object, **_kwargs: object) -> None:
        raise AssertionError("descriptor projection requested primality work")

    monkeypatch.setattr(certificate, "fermat_depth_certificate", forbidden_certificate)
    monkeypatch.setattr(
        certificate, "mersenne_depth_certificate", forbidden_certificate
    )
    result = run_probe()
    assert result["status"] == "PASS"
    assert result["max_doubling_ratio"] < MAX_DOUBLING_RATIO < 4.0
    assert result["special"]["fermat"]["descriptor_bits"] > 0
    assert result["special"]["mersenne"]["descriptor_bits"] > 0
    assert {row["work_unit"] for row in result["series"]["prime"]} == {
        "prime-projection-work"
    }
    assert {row["work_unit"] for row in result["series"]["collatz"]} == {
        "action-compositions"
    }
