"""Independent literal-source binding and substitution controls for RUP miter."""

from dataclasses import replace
from pathlib import Path

import pytest

from devtools.verification import rail_cycle_rup, rail_overlap
from devtools.verification.rail_cycle_source_verify import verify_source_return
from devtools.verification.rail_joint_invariant import (
    advance_rail_aperture,
    rail_prefix_image,
    scan_fixture,
)
from devtools.verification.rup_lrat import verify


@pytest.mark.parametrize(
    "seed,cut,counts",
    (
        (12, 108, (315, 586, 22)),
        (37, 188, (336, 959, 36)),
        (97, 157, (298, 432, 14)),
        (97, 158, (316, 684, 28)),
        (196, 151, (297, 426, 14)),
        (196, 152, (332, 739, 28)),
    ),
)
def test_independent_literal_source_binds_boundary(
    tmp_path: Path, seed: int, cut: int, counts: tuple[int, int, int]
) -> None:
    produced = rail_cycle_rup.generate(seed, tmp_path, cut=cut)
    tag = (
        f"seed{seed}-cover-return"
        if seed in (12, 37)
        else f"seed{seed}-cut{cut}-cover-return"
    )
    result = verify_source_return(
        seed, tmp_path / f"{tag}.cnf", tmp_path / f"{tag}.lrat", cut=cut
    )
    assert result["checker"] == counts
    period = produced["period"]
    assert type(period) is int
    assert result["checked_phases"] == 2 * period
    assert result["anchor_words"] == produced["anchor_words"]
    assert result["cnf_sha256"] == produced["cnf_sha256"]


def test_substitution_with_equal_cardinality_is_rejected(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    fixture = rail_cycle_rup.source_fixture(12)
    actual = rail_overlap.compose_rail_cover_return(fixture, scan_fixture(fixture), 5)

    def rotate_cover(
        cover: tuple[frozenset[bytes], ...],
    ) -> tuple[frozenset[bytes], ...]:
        return tuple(
            frozenset(bytes((digit + 1) % 10 for digit in word) for word in bucket)
            for bucket in cover
        )

    forged = replace(
        actual,
        entry=rotate_cover(actual.entry),
        anchor=rotate_cover(actual.anchor),
        image=rotate_cover(actual.image),
    )
    assert tuple(map(len, forged.anchor)) == tuple(map(len, actual.anchor))

    def substituted(*_args: object) -> rail_overlap.RailCoverReturn:
        return forged

    monkeypatch.setattr(rail_cycle_rup, "compose_rail_cover_return", substituted)
    rail_cycle_rup.generate(12, tmp_path)
    cnf, proof = (
        tmp_path / "seed12-cover-return.cnf",
        tmp_path / "seed12-cover-return.lrat",
    )
    assert verify(cnf, proof) == (315, 586, 22)
    with pytest.raises(
        ValueError, match="does not match independently reconstructed source"
    ):
        verify_source_return(12, cnf, proof)


def test_unused_commitment_unit_tamper_cannot_spoof_source(tmp_path: Path) -> None:
    rail_cycle_rup.generate(12, tmp_path)
    cnf, proof = (
        tmp_path / "seed12-cover-return.cnf",
        tmp_path / "seed12-cover-return.lrat",
    )
    lines = cnf.read_text(encoding="ascii").splitlines()
    value = int(lines[1].split()[0])
    lines[1] = f"{-value} 0"
    cnf.write_text("\n".join(lines) + "\n", encoding="ascii")
    # The 256 source-commitment units are deliberately not RUP hints. A bare
    # UNSAT proof cannot authenticate their values; the independent binder must.
    assert verify(cnf, proof) == (315, 586, 22)
    with pytest.raises(
        ValueError, match="does not match independently reconstructed source"
    ):
        verify_source_return(12, cnf, proof)


def test_verifier_does_not_call_producer_actions(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    rail_cycle_rup.generate(12, tmp_path)

    def forbidden(*_args: object, **_kwargs: object) -> object:
        raise AssertionError("producer implementation must not be called")

    monkeypatch.setattr(rail_overlap, "advance_rail_windows", forbidden)
    monkeypatch.setattr(rail_overlap, "rail_prefix_image", forbidden)
    monkeypatch.setattr(rail_overlap, "rail_driver", forbidden)
    monkeypatch.setattr(rail_cycle_rup, "scan_fixture", forbidden)
    monkeypatch.setattr(rail_cycle_rup, "compose_rail_cover_return", forbidden)
    result = verify_source_return(
        12, tmp_path / "seed12-cover-return.cnf", tmp_path / "seed12-cover-return.lrat"
    )
    assert result["checker"] == (315, 586, 22)


def test_rejects_proof_and_unavailable_source(tmp_path: Path) -> None:
    rail_cycle_rup.generate(12, tmp_path)
    cnf, proof = (
        tmp_path / "seed12-cover-return.cnf",
        tmp_path / "seed12-cover-return.lrat",
    )
    # The bare checker already covers a negative hint. Here an otherwise
    # valid prefix must not establish the source claim without its final conflict.
    additions = proof.read_bytes().splitlines(keepends=True)
    assert len(additions) > 1
    proof.write_bytes(b"".join(additions[:-1]))
    with pytest.raises(ValueError, match="empty RUP clause"):
        verify_source_return(12, cnf, proof)
    with pytest.raises(ValueError, match="unsupported source"):
        verify_source_return(37, cnf, proof, cut=481)


def test_rup_checks_the_bound_snapshot(tmp_path: Path) -> None:
    cnf = tmp_path / "other.cnf"
    proof = tmp_path / "other.lrat"
    cnf.write_bytes(b"p cnf 1 2\n1 0\n-1 0\n")
    proof.write_bytes(b"3 0 1 2 0\n")
    assert verify(cnf, proof) == (1, 2, 1)
    with pytest.raises(ValueError, match="boundary CNF"):
        verify(cnf, proof, expected_cnf=b"p cnf 1 1\n1 0\n")


def test_seed196_first_image_distinguishes_feedback_and_both_exteriors() -> None:
    fixture = rail_cycle_rup.source_fixture(196, 151)
    rail = scan_fixture(fixture).far

    def word(tick: int, start: int, stop: int) -> bytes:
        return bytes(rail[cut][tick] for cut in range(start, stop))

    prefix = word(3005, 1, 151)
    successor = word(3006, 1, 151)
    assert prefix == word(3197, 1, 151)
    assert successor == word(3198, 1, 151)
    assert prefix[-8:] == bytes(map(int, "60720232"))
    assert successor[-8:] == bytes(map(int, "21440465"))
    assert rail_prefix_image(fixture, 3005, prefix, 5) == successor
    assert rail_prefix_image(fixture, 3005, prefix, 0) == successor[:-1] + bytes([4])

    aperture = word(3005, 151, 161)
    assert aperture == bytes(map(int, "7932135535"))
    assert word(3197, 151, 161) == bytes(map(int, "7608442258"))
    assert word(3198, 151, 161) == bytes(map(int, "5216884517"))
    images = {
        advance_rail_aperture(fixture, 3005, prefix[-1], aperture, exterior)
        for exterior in (0, 5)
    }
    assert images == {bytes(map(int, "5864271070")), bytes(map(int, "5864271071"))}
    assert word(3006, 151, 161) in images
    windows = tuple(frozenset([aperture[i : i + 5]]) for i in range(6))
    result = rail_overlap.advance_rail_windows(windows, prefix[-1], True, False, 2)
    for index, bucket in enumerate(result):
        assert bucket == {image[index : index + 5] for image in images}
