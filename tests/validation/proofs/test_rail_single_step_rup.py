"""Single reachable guard steps; these do not establish a cyclic return."""

from dataclasses import replace
from pathlib import Path

import pytest

from devtools.verification import rail_single_step_rup as pilot
from devtools.verification.rup_lrat import verify


@pytest.mark.parametrize("seed", [12, 37])
@pytest.mark.parametrize("stage", ["anchor", "demand", "wrap"])
def test_reachable_source_step_and_wrap_metadata(
    tmp_path: Path, seed: int, stage: str
) -> None:
    result = pilot.generate(seed, stage, tmp_path)
    assert result["seed"] == seed
    assert result["guard_windows"] == (10 if seed == 12 else 17)
    assert result["distinct_exterior_outputs"] is (stage == "demand")
    if stage == "wrap":
        assert result["next_phase"] == 0
    assert result["checker"] == (
        (153, 742, 3)
        if seed == 12 and stage == "demand"
        else (153, 741, 3)
        if seed == 12
        else (230, 1183, 3)
        if stage == "demand"
        else (230, 1182, 3)
    )


def test_corrupt_proof_and_source_model_refuse(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    pilot.generate(37, "demand", tmp_path)
    cnf, proof = tmp_path / "seed37-demand.cnf", tmp_path / "seed37-demand.lrat"
    lines = proof.read_text(encoding="ascii").splitlines()
    tokens = lines[0].split()
    first_zero = tokens.index("0")
    tokens[first_zero + 1] = "-1"
    lines[0] = " ".join(tokens)
    proof.write_text("\n".join(lines) + "\n", encoding="ascii")
    with pytest.raises(ValueError):
        verify(cnf, proof)

    original = pilot.advance_rail_windows

    def wrong_cover(*args: object, **kwargs: object) -> tuple[frozenset[bytes], ...]:
        result = original(*args, **kwargs)  # type: ignore[arg-type]
        return (frozenset(), *result[1:])

    monkeypatch.setattr(pilot, "advance_rail_windows", wrong_cover)
    with pytest.raises(ValueError, match="escapes proposed cover"):
        pilot.generate(37, "demand", tmp_path)


def test_bad_feedback_and_entry_fail_before_emitting(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    old_prefix = pilot.rail_prefix_image

    def corrupt_prefix(*args: object, **kwargs: object) -> bytes:
        return bytes(len(old_prefix(*args, **kwargs)))  # type: ignore[arg-type]

    monkeypatch.setattr(pilot, "rail_prefix_image", corrupt_prefix)
    with pytest.raises(ValueError, match="feedback mismatch"):
        pilot.generate(12, "demand", tmp_path)
    assert not list(tmp_path.iterdir())
    monkeypatch.setattr(pilot, "rail_prefix_image", old_prefix)
    fixture = next(
        f for f in pilot.FIXTURES if (f.seed, f.rail, f.cut) == (37, "near", 188)
    )
    bad = replace(fixture, aperture="0" * fixture.aperture_width)
    monkeypatch.setattr(
        pilot, "FIXTURES", tuple(bad if f is fixture else f for f in pilot.FIXTURES)
    )
    with pytest.raises(ValueError, match="entry mismatch"):
        pilot.generate(37, "anchor", tmp_path)
    assert not list(tmp_path.iterdir())
