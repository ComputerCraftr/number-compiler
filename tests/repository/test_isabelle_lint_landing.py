"""Changed proof owners and durable lint evidence fail closed."""

import json
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import Mock

import pytest

from devtools.checks import isabelle_lint_landing as gate


def test_root_blocks_do_not_add_an_unchanged_sibling() -> None:
    old = "session A = HOL +\n  theories A\n"
    new = old + "\nsession B = HOL +\n  theories B\n"
    assert gate.root_blocks(old)["A"] == gate.root_blocks(new)["A"]
    assert set(gate.root_blocks(new)) == {"A", "B"}
    with pytest.raises(ValueError, match="duplicate"):
        gate.root_blocks(old + old)


def test_changed_owners_include_new_theory_and_only_changed_root_session(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    sessions = (
        SimpleNamespace(name="A", directory=Path("x"), theories=("A",)),
        SimpleNamespace(name="B", directory=Path("y"), theories=("B",)),
    )
    monkeypatch.setattr(gate, "discover_sessions", Mock(return_value=sessions))
    old = b"session A = HOL +\n  theories A\n"
    new = old + b"\nsession B = HOL +\n  theories B\n"

    def fake_git(_root: Path, *args: str) -> bytes:
        if args[0] == "diff":
            return b"M\0proofs/isabelle/ROOT\0A\0proofs/isabelle/y/B.thy\0"
        return old if args[-1].startswith("base:") else new

    monkeypatch.setattr(gate, "_git", fake_git)
    assert gate.changed_owners(tmp_path, "base", "head") == {"B"}
    monkeypatch.setattr(
        gate, "_git", Mock(return_value=b"M\0proofs/isabelle/y/opaque.ML\0")
    )
    empty = gate.ProofSnapshot({}, {}, {}, frozenset())
    monkeypatch.setattr(gate, "git_proof_snapshot", Mock(return_value=empty))
    with pytest.raises(ValueError, match="unregistered or unreferenced"):
        gate.changed_owners(tmp_path, "base", "head")


def test_missing_receipt_cannot_authorize_landing(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    monkeypatch.setattr(gate, "changed_owners", Mock(return_value=frozenset({"A"})))
    monkeypatch.delenv(gate.RECEIPT_ENV, raising=False)
    with pytest.raises(ValueError, match="missing mandatory"):
        gate.require_receipts(tmp_path, "base", "head")


def test_artifact_digest_rejects_missing_or_symlink(tmp_path: Path) -> None:
    artifact = tmp_path / "report.json"
    with pytest.raises(ValueError, match="unsafe"):
        gate.artifact_digest(artifact)
    artifact.write_text(json.dumps({"reports": []}))
    first = gate.artifact_digest(artifact)
    artifact.write_text("{}")
    assert gate.artifact_digest(artifact) != first
    link = tmp_path / "link"
    link.symlink_to(artifact)
    with pytest.raises(ValueError, match="unsafe"):
        gate.artifact_digest(link)


def test_receipt_is_bound_to_source_and_all_report_bytes(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    from devtools.checks.isabelle_semantic_lint import (
        MANDATORY,
        REVISION,
        SOURCE_SHA256,
    )

    source = {
        "git_commit": "head",
        "git_tree": "tree",
        "git_object_format": "sha1",
        "git_dirty": False,
    }
    directory = tmp_path / "A"
    directory.mkdir()
    (directory / "lint.json").write_text(
        json.dumps({"reports": [{"theory": "A.T", "results": []}]})
    )
    for name in ("fresh.log", "lint.log", "inventory.log", "rules.log"):
        (directory / name).write_text("clean")
    origin = tmp_path / "origin.json"
    record = {
        "source": source,
        "session": "A",
        "component_revision": REVISION,
        "component_sha256": SOURCE_SHA256,
        "rules": sorted(MANDATORY),
        "report_sha256": gate.artifact_digest(directory / "lint.json"),
        "fresh_sha256": gate.artifact_digest(directory / "fresh.log"),
        "lint_log_sha256": gate.artifact_digest(directory / "lint.log"),
        "inventory_sha256": gate.artifact_digest(directory / "inventory.log"),
        "rules_sha256": gate.artifact_digest(directory / "rules.log"),
    }
    origin.write_text(json.dumps(record))
    monkeypatch.setenv(gate.RECEIPT_ENV, str(tmp_path))
    monkeypatch.setattr(gate, "changed_owners", Mock(return_value=frozenset({"A"})))
    monkeypatch.setattr(
        gate, "require_durable_receipt_root", Mock(return_value=tmp_path)
    )
    monkeypatch.setattr(gate, "origin_path", Mock(return_value=origin))
    monkeypatch.setattr(
        gate,
        "discover_sessions",
        Mock(return_value=(SimpleNamespace(name="A", theories=("T",)),)),
    )
    monkeypatch.setattr(
        gate,
        "git_source",
        Mock(
            return_value=SimpleNamespace(
                dirty=False, commit="head", as_dict=lambda: source
            )
        ),
    )
    gate.require_receipts(tmp_path, "base", "head")
    (directory / "lint.json").write_text("{}")
    with pytest.raises(ValueError, match="changed or foreign"):
        gate.require_receipts(tmp_path, "base", "head")
    record["source"] = {**source, "git_tree": "foreign"}
    origin.write_text(json.dumps(record))
    with pytest.raises(ValueError, match="changed or foreign"):
        gate.require_receipts(tmp_path, "base", "head")


def test_freshness_and_dispatch_fail_closed(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    from devtools.checks import isabelle_format_ratchet, main_landing
    from devtools.checks.isabelle_preflight import freshness_status

    process = {
        "cleanup_confirmed": True,
        "git_state_stable_for_mode": True,
        "process_outcome": "completed",
        "child_returncode": 0,
    }
    with pytest.raises(ValueError, match="incomplete|complete"):
        freshness_status(
            "Session X/S\nSkipping S ...\nUnfinished session(s): S\n", ("S",), process
        )
    with pytest.raises(ValueError, match="incomplete"):
        freshness_status("", ("S",), process)
    tmp_path = tmp_path.resolve()
    monkeypatch.chdir(tmp_path)

    def fake_git(*args: str, **_kwargs: object) -> bytes:
        if args[:2] == ("rev-parse", "--show-toplevel"):
            return str(tmp_path).encode()
        if args[0] == "symbolic-ref":
            return b"refs/heads/topic"
        return b"proofs/isabelle/x/T.thy\n"

    monkeypatch.setattr(main_landing, "git", fake_git)
    monkeypatch.setattr(main_landing, "require_active_handoff", Mock(return_value=None))
    monkeypatch.setattr(main_landing, "landing_identity", Mock(return_value={}))
    monkeypatch.setattr(isabelle_format_ratchet, "check_changed", Mock(return_value=0))
    calls = Mock()
    monkeypatch.setattr(gate, "require_receipts", calls)
    main_landing.preflight(
        "proof", "base", "head", ("git", "diff", "--check", "origin/main")
    )
    calls.assert_not_called()
    main_landing.preflight(
        "runtime", "base", "head", ("git", "push", "origin", "head:refs/heads/main")
    )
    calls.assert_called_once_with(tmp_path, "base", "head")


def test_shared_ml_owners_and_unregistered_reference() -> None:
    snapshot = gate.ProofSnapshot(
        {"one/A.thy": "A", "two/B.thy": "B"},
        {},
        {"shared/x.ML": frozenset({"one/A.thy", "two/B.thy"})},
        frozenset({"A", "B"}),
    )
    assert gate.resource_owners(snapshot, "shared/x.ML") == {"A", "B"}
    invalid = gate.ProofSnapshot(
        snapshot.owners,
        {},
        {"shared/x.ML": frozenset({"one/A.thy", "unregistered.thy"})},
        snapshot.sessions,
    )
    with pytest.raises(ValueError, match="unregistered or unreferenced"):
        gate.resource_owners(invalid, "shared/x.ML")
    with pytest.raises(ValueError, match="unregistered or unreferenced"):
        gate.resource_owners(snapshot, "shared/missing.ML")


def test_deleted_theory_rejects_dangling_import(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    session = SimpleNamespace(name="A", directory=Path("x"), theories=("Kept",))
    monkeypatch.setattr(gate, "discover_sessions", Mock(return_value=(session,)))
    old = gate.ProofSnapshot(
        {"proofs/isabelle/x/Old.thy": "A"}, {}, {}, frozenset({"A"})
    )
    new = gate.ProofSnapshot(
        {}, {"Kept": ("proofs/isabelle/x/Kept.thy", ("Old",))}, {}, frozenset({"A"})
    )
    monkeypatch.setattr(gate, "git_proof_snapshot", Mock(side_effect=(old, new)))
    monkeypatch.setattr(
        gate, "_git", Mock(return_value=b"D\0proofs/isabelle/x/Old.thy\0")
    )
    with pytest.raises(ValueError, match="dangling"):
        gate.changed_owners(tmp_path, "base", "head")


def test_rename_and_ml_edit_cover_old_and_new_owners(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    sessions = (
        SimpleNamespace(name="A", directory=Path("x"), theories=("New",)),
        SimpleNamespace(name="B", directory=Path("y"), theories=("Other",)),
    )
    monkeypatch.setattr(gate, "discover_sessions", Mock(return_value=sessions))
    old = gate.ProofSnapshot(
        {"proofs/isabelle/x/Old.thy": "A", "proofs/isabelle/x/User.thy": "A"},
        {"Old": ("proofs/isabelle/x/Old.thy", ())},
        {"proofs/isabelle/shared/x.ML": frozenset({"proofs/isabelle/x/User.thy"})},
        frozenset({"A", "B"}),
    )
    new = gate.ProofSnapshot(
        {"proofs/isabelle/x/New.thy": "A", "proofs/isabelle/y/User.thy": "B"},
        {"New": ("proofs/isabelle/x/New.thy", ())},
        {"proofs/isabelle/shared/x.ML": frozenset({"proofs/isabelle/y/User.thy"})},
        frozenset({"A", "B"}),
    )
    monkeypatch.setattr(gate, "git_proof_snapshot", Mock(side_effect=(old, new)))
    monkeypatch.setattr(
        gate,
        "_git",
        Mock(
            return_value=(
                b"D\0proofs/isabelle/x/Old.thy\0A\0proofs/isabelle/x/New.thy\0"
                b"M\0proofs/isabelle/shared/x.ML\0"
            )
        ),
    )
    assert gate.changed_owners(tmp_path, "base", "head") == {"A", "B"}


def test_retirement_requires_a_surviving_checked_owner(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    path = "proofs/isabelle/x/T.thy"
    sessions = (
        SimpleNamespace(
            name="B",
            directory=Path("x"),
            theories=("T",),
            parent="HOL",
            dependencies=(),
        ),
    )
    monkeypatch.setattr(gate, "discover_sessions", Mock(return_value=sessions))
    old = gate.ProofSnapshot({path: "A"}, {"T": (path, ())}, {}, frozenset({"A", "B"}))
    current = gate.ProofSnapshot({path: "B"}, {"T": (path, ())}, {}, frozenset({"B"}))

    def select(snapshot: gate.ProofSnapshot) -> frozenset[str]:
        monkeypatch.setattr(
            gate, "git_proof_snapshot", Mock(side_effect=(old, snapshot))
        )
        monkeypatch.setattr(
            gate,
            "_git",
            Mock(
                side_effect=(
                    b"M\0proofs/isabelle/ROOT\0",
                    b"session A = HOL +\n  theories T\nsession B = HOL +\n",
                    b"session B = HOL +\n  theories T\n",
                )
            ),
        )
        return gate.changed_owners(tmp_path, "base", "head")

    assert select(current) == {"B"}
    orphan = gate.ProofSnapshot({}, current.theories, {}, current.sessions)
    with pytest.raises(ValueError, match="unowned"):
        select(orphan)
    dangling = gate.ProofSnapshot(
        current.owners, {"T": (path, ("A.T",))}, {}, current.sessions
    )
    with pytest.raises(ValueError, match="still imported"):
        select(dangling)
