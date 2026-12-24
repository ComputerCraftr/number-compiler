"""Small synthetic importer controls; not physical rail certificates."""

import hashlib
import json
from pathlib import Path

import pytest

from devtools.verification import rail_rup_import as importer


def _fixture(root: Path) -> tuple[Path, Path, Path]:
    producer = root / "cli-12-108"
    check = root / "check-12-108"
    artifacts = producer / "verification/rail_cycle_rup"
    artifacts.mkdir(parents=True)
    check.mkdir()
    cnf = (
        "p cnf 257 258\n"
        + "".join(f"{i} 0\n" for i in range(1, 257))
        + "257 0\n-257 0\n"
    ).encode()
    proof = b"259 0 257 258 0\n"
    cnf_path = artifacts / "seed12-cover-return.cnf"
    proof_path = artifacts / "seed12-cover-return.lrat"
    cnf_path.write_bytes(cnf)
    proof_path.write_bytes(proof)
    git = {
        "git_commit": "032eda5acee5891a030040c78c3c070a7828d745",
        "git_tree": "89eedf9d4c329ef2b24ae1dbf952e55383aaf4e0",
        "git_dirty": False,
    }
    guard = {
        "outcome": "completed",
        "child_returncode": 0,
        "cleanup_confirmed": True,
        "git_source_before": git,
        "git_source_after": git,
    }
    for directory in (producer, check):
        (directory / "guard.json").write_text(json.dumps(guard), encoding="utf-8")
    common = {
        "seed": 12,
        "cut": 108,
        "period": 576,
        "anchor_words": 1,
        "cnf_sha256": hashlib.sha256(cnf).hexdigest(),
        "checker": [257, 258, 1],
    }
    (check / "stdout.log").write_text(
        json.dumps({**common, "checked_phases": 1152}), encoding="utf-8"
    )
    producer_report = producer / "stdout.log"
    producer_report.write_text(
        json.dumps(
            {
                **common,
                "boundary_sha256": "ff" * 32,
                "proof_sha256": hashlib.sha256(proof).hexdigest(),
            }
        ),
        encoding="utf-8",
    )
    return cnf_path, proof_path, producer_report


def test_retained_snapshot_import_and_typed_render(tmp_path: Path) -> None:
    _fixture(tmp_path)
    imported = importer.load_retained(tmp_path, 12, 108)
    assert (imported.variables, len(imported.clauses), len(imported.lines)) == (
        257,
        258,
        1,
    )
    assert imported.clauses[0] == ((1, True),)
    assert imported.lines == (((), (257, 258)),)
    result = importer.render(imported, 12, 108)
    assert "definition rail_12_108_db :: rup_db" in result
    assert 'definition rail_12_108_proof :: "rup_line list"' in result
    assert "sorry" not in result and "axiomatization" not in result


def test_source_unit_tamper_refused_even_if_producer_digest_changes(
    tmp_path: Path,
) -> None:
    cnf, _, report = _fixture(tmp_path)
    altered = cnf.read_bytes().replace(b"\n1 0\n", b"\n-1 0\n", 1)
    cnf.write_bytes(altered)
    producer = json.loads(report.read_bytes())
    producer["cnf_sha256"] = hashlib.sha256(altered).hexdigest()
    report.write_text(json.dumps(producer), encoding="utf-8")
    with pytest.raises(ValueError, match="source-bound CNF digest"):
        importer.load_retained(tmp_path, 12, 108)


def test_fresh_source_requires_byte_exact_cnf(tmp_path: Path) -> None:
    cnf, proof, _ = _fixture(tmp_path)
    source = cnf.read_bytes()
    assert importer.parse_bound(source, proof.read_bytes(), source).variables == 257
    altered = source.replace(b"\n1 0\n", b"\n-1 0\n", 1)
    # Both formulas remain RUP-unsatisfiable; exact source binding must win.
    assert importer.verify_snapshot(altered, proof.read_bytes()) == (257, 258, 1)
    with pytest.raises(ValueError, match="independently reconstructed source"):
        importer.parse_bound(altered, proof.read_bytes(), source)


def test_source_mode_reconstructs_before_accepting_cnf(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from devtools.verification import rail_cycle_source_verify as source_verifier

    cnf, proof, _ = _fixture(tmp_path)
    expected = cnf.read_bytes()
    source = object()
    calls: list[tuple[int, int | None]] = []

    def reconstruct(seed: int, *, cut: int | None = None) -> object:
        calls.append((seed, cut))
        return source

    def boundary(actual: object) -> bytes:
        assert actual is source
        return expected

    monkeypatch.setattr(source_verifier, "reconstruct", reconstruct)
    monkeypatch.setattr(source_verifier, "_boundary_cnf", boundary)
    assert importer.load_source_bound(12, 108, cnf, proof).variables == 257
    assert calls == [(12, 108)]
    cnf.write_bytes(expected.replace(b"\n1 0\n", b"\n-1 0\n", 1))
    with pytest.raises(ValueError, match="independently reconstructed source"):
        importer.load_source_bound(12, 108, cnf, proof)


def test_hint_mutation_rejected_even_with_forged_producer_digest(
    tmp_path: Path,
) -> None:
    _, proof, report = _fixture(tmp_path)
    altered = b"259 0 1 258 0\n"
    proof.write_bytes(altered)
    producer = json.loads(report.read_bytes())
    producer["proof_sha256"] = hashlib.sha256(altered).hexdigest()
    report.write_text(json.dumps(producer), encoding="utf-8")
    with pytest.raises(ValueError, match="not unit|unused hints|did not derive"):
        importer.load_retained(tmp_path, 12, 108)


@pytest.mark.parametrize(
    "proof",
    (
        b"259 0 -257 258 0\n",
        b"260 0 257 258 0\n",
        b"259 0 259 258 0\n",
        b"259 0 257 258 0",
        b"259 d 1 0\n",
    ),
)
def test_unsupported_hint_or_syntax_fails_closed(tmp_path: Path, proof: bytes) -> None:
    cnf, _, _ = _fixture(tmp_path)
    with pytest.raises(ValueError):
        importer.parse(cnf.read_bytes(), proof)
