"""The source-cycle release gate requires exact concrete proof authority."""

from pathlib import Path

import pytest

from devtools.checks import isabelle_proof_index as index
from devtools.checks.isabelle_syntax import Session


def _audit(
    tmp_path: Path,
    *,
    excluded: bool = False,
    b32: bool = False,
    retired: bool = False,
    foreign_owner: bool = False,
    omit_global: bool = False,
    omit_compiled_writer: bool = False,
    wrong_writer_session: bool = False,
) -> dict[str, object]:
    directory = tmp_path / "comma"
    authorities = dict(index._COMMA_RELEASE_AUTHORITIES)
    if foreign_owner:
        authorities["comma_source20_global_decimal_root"] = (
            "WrongOwner",
            "Comma_P5_Global_Root",
        )
    registered = {
        owner: session for owner, session in index._COMMA_RELEASE_AUTHORITIES.values()
    }
    dependencies = sorted(
        set(registered.values()) - {index._COMMA_RELEASE_SESSION_ROOT}
    )
    if omit_global:
        dependencies.remove("Comma_P5_Global_Root")
    if omit_compiled_writer:
        dependencies.remove("Comma_Source_Cycle_Compiled_Writer")
    if wrong_writer_session:
        registered["Comma_Source_Round_Writer"] = "Foreign_Writer_Session"
    if excluded:
        dependencies.append("Comma_Bounded_Decade_Regression_Level2")
    if b32:
        dependencies.append("Comma_Symbolic_B32_Row")
    sessions = [Session(name, directory, "HOL", (), ()) for name in dependencies]
    sessions.append(
        Session(
            index._COMMA_RELEASE_SESSION_ROOT, directory, "HOL", tuple(dependencies), ()
        )
    )
    return index.comma_release_owner_audit(
        sessions=tuple(sessions),
        registered=registered,
        imports_by_theory={name: () for name in registered},
        ml_references={},
        ml_sources={},
        theory_sources={"Comma_Source_Cycle_Release": "lemma comma_finite_macro: True"}
        if retired
        else {},
        theorem_owners={
            name: [owner] for name, (owner, _session) in authorities.items()
        },
        repository=tmp_path,
    )


def test_cycle_candidate_requires_complete_concrete_closure(tmp_path: Path) -> None:
    assert _audit(tmp_path)["status"] == "PASS"
    missing = _audit(tmp_path, omit_global=True)
    assert missing["status"] == "FAIL"
    assert "comma_source20_global_decimal_root" in str(missing["violations"])
    assert "comma_source20_least_positive_unbounded" in str(missing["violations"])


def test_cycle_candidate_rejects_other_owner_and_bounded_fixture(
    tmp_path: Path,
) -> None:
    wrong = _audit(tmp_path, foreign_owner=True)
    assert wrong["status"] == "FAIL"
    assert "missing concrete authority in Comma_P5_Global_Root" in str(
        wrong["violations"]
    )
    excluded = _audit(tmp_path, excluded=True)
    assert excluded["status"] == "FAIL"
    assert "Comma_Bounded_Decade_Regression_Level2" in str(excluded["violations"])


def test_cycle_candidate_retains_legacy_bans(tmp_path: Path) -> None:
    b32 = _audit(tmp_path, b32=True)
    assert b32["status"] == "FAIL"
    assert "Comma_Symbolic_B32_Row" in str(b32["violations"])
    retired = _audit(tmp_path, retired=True)
    assert retired["status"] == "FAIL"
    assert "comma_finite_macro" in str(retired["violations"])


def test_cycle_candidate_needs_concrete_writer_and_registered_owner(
    tmp_path: Path,
) -> None:
    missing = _audit(tmp_path, omit_compiled_writer=True)
    assert missing["status"] == "FAIL"
    assert "comma_source_cycle_compiled_writer_checked" in str(missing["violations"])
    wrong = _audit(tmp_path, wrong_writer_session=True)
    assert wrong["status"] == "FAIL"
    assert "comma_source_round_writer_sound" in str(wrong["violations"])


def test_release_cli_reports_and_enforces_cycle_owner(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    import sys

    status = "FAIL"

    def snapshot() -> dict[str, object]:
        return {
            "sessions": [],
            "theories": [],
            "comma_release_owner": {"status": status},
        }

    monkeypatch.setattr(index, "build_index", snapshot)
    monkeypatch.setattr(sys, "argv", ["proof-index", "--require-comma-release-owner"])
    assert index.main() == 1
    status = "PASS"
    assert index.main() == 0
