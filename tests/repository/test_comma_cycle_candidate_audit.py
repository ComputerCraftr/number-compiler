"""The source-cycle release gate requires exact concrete proof authority."""

from pathlib import Path

import pytest

from devtools.checks import isabelle_proof_index as index
from devtools.checks.isabelle_syntax import Session
from number_compiler.arithmetic.contracts.input_validation import is_object_tuple

_CYCLE_ROOT = "Comma_Source_Cycle_Release"
_ENTRY_ROOT = "Comma_Source_Entry_Release"
_GLOBAL_ROOT = "Comma_P5_Global_Root"
_COMPILED_WRITER = "Comma_Source_Cycle_Compiled_Writer"


def _audit(tmp_path: Path, fault: str = "") -> dict[str, object]:
    directory = tmp_path / "comma"
    registered = {
        owner: session for owner, session in index.comma_release_authorities().values()
    }
    theorem_owners = {
        name: [owner] for name, (owner, _) in index.comma_release_authorities().items()
    }
    dependencies = set(registered.values()) - {_CYCLE_ROOT}
    omitted = {"global-closure": _GLOBAL_ROOT, "compiled-writer": _COMPILED_WRITER}
    excluded = {
        "bounded-regression": "Comma_Bounded_Decade_Regression_Level2",
        "b32": "Comma_Symbolic_B32_Row",
    }
    if fault in omitted:
        dependencies.remove(omitted[fault])
    if fault in excluded:
        dependencies.add(excluded[fault])
    if fault == "foreign-theory":
        registered["WrongOwner"] = _GLOBAL_ROOT
        theorem_owners["comma_source20_global_decimal_root"] = ["WrongOwner"]
    if fault == "foreign-writer-session":
        registered["Comma_Source_Round_Writer"] = "Foreign_Writer_Session"
        dependencies.add("Foreign_Writer_Session")

    sessions = [
        Session(name, directory, "HOL", (), ()) for name in sorted(dependencies)
    ]
    sessions.append(
        Session(_CYCLE_ROOT, directory, "HOL", tuple(sorted(dependencies)), ())
    )
    if fault != "entry-root":
        sessions.append(
            Session(_ENTRY_ROOT, directory, _CYCLE_ROOT, (), (_ENTRY_ROOT,))
        )
        registered[_ENTRY_ROOT] = _ENTRY_ROOT
        theorem_owners["comma_source_entry_release_checked"] = [_ENTRY_ROOT]

    return index.comma_release_owner_audit(
        sessions=tuple(sessions),
        registered=registered,
        imports_by_theory={name: () for name in registered},
        ml_references={},
        ml_sources={},
        theory_sources={_CYCLE_ROOT: "lemma comma_finite_macro: True"}
        if fault == "retired-theorem"
        else {},
        theorem_owners=theorem_owners,
        repository=tmp_path,
    )


def test_cycle_candidate_requires_complete_concrete_closure(tmp_path: Path) -> None:
    result = _audit(tmp_path)
    assert result["status"] == "PASS"
    assert not result["violations"]


@pytest.mark.parametrize(
    ("fault", "findings"),
    (
        (
            "entry-root",
            (
                "required production session is not registered: Comma_Source_Entry_Release",
            ),
        ),
        (
            "global-closure",
            (
                "comma_source20_global_decimal_root: missing concrete authority in Comma_P5_Global_Root",
                "comma_source20_least_positive_unbounded: missing concrete authority in Comma_P5_Global_Root",
            ),
        ),
        (
            "compiled-writer",
            (
                "comma_source_cycle_compiled_writer_checked: missing concrete authority in Comma_Source_Cycle_Compiled_Writer",
            ),
        ),
        (
            "foreign-theory",
            (
                "comma_source20_global_decimal_root: missing concrete authority in Comma_P5_Global_Root",
            ),
        ),
        (
            "foreign-writer-session",
            (
                "comma_source_round_writer_sound: missing concrete authority in Comma_Source_Round_Writer",
            ),
        ),
        (
            "bounded-regression",
            (
                "Comma_Bounded_Decade_Regression_Level2: retired or bounded proof session in release ancestry",
            ),
        ),
        (
            "b32",
            (
                "Comma_Symbolic_B32_Row: retired or bounded proof session in release ancestry",
            ),
        ),
        ("retired-theorem", ("retired release authority: comma_finite_macro",)),
    ),
)
def test_cycle_candidate_rejects_incomplete_or_foreign_authority(
    tmp_path: Path, fault: str, findings: tuple[str, ...]
) -> None:
    result = _audit(tmp_path, fault)
    assert result["status"] == "FAIL"
    violations = result["violations"]
    assert is_object_tuple(violations)
    assert all(isinstance(row, str) for row in violations)
    for finding in findings:
        assert any(isinstance(row, str) and finding in row for row in violations)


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
