"""Source-derived cutover ownership checks for the comma release sessions."""

from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import TypeGuard, cast

import pytest

from devtools.checks import isabelle_proof_index as index
from devtools.paths import isabelle_root
from number_compiler.arithmetic.contracts.input_validation import string_keyed_mapping


def _records(value: object) -> tuple[Mapping[str, object], ...] | None:
    if type(value) not in {list, tuple}:
        return None
    rows: list[Mapping[str, object]] = []
    for item in cast(Sequence[object], value):
        row = string_keyed_mapping(item)
        if row is None:
            return None
        rows.append(row)
    return tuple(rows)


def _strings(value: object) -> TypeGuard[Sequence[str]]:
    if type(value) not in {list, tuple}:
        return False
    return all(type(item) is str for item in cast(Sequence[object], value))


def _release_owner_fixture(
    root: Path,
    monkeypatch: pytest.MonkeyPatch,
    *,
    production_compiler: bool,
    audit_compiler: bool,
    future_imports: str = "B1",
    production_source_override: str | None = None,
    symbolic_authority: bool = True,
    audit_theory_body: str = "",
    bridge_body: str = "",
) -> None:
    proof_root = isabelle_root(root)
    comma = proof_root / "families" / "comma"
    b1 = comma / "b1"
    future = comma / "future"
    entry = comma / "entry"
    audit = comma / "audit"
    for directory in (b1, future, entry, audit):
        directory.mkdir(parents=True)
    (proof_root / "ROOTS").write_text("families/comma\n")
    (comma / "ROOT").write_text(
        "session Comma_Fixture_Parent in b1 = HOL +\n"
        "  theories\n    Bridge B1\n"
        "session Comma_Source_Cycle_Release in future = Comma_Fixture_Parent +\n"
        "  theories\n    Future\n"
        "session Comma_Source_Entry_Release in entry = Comma_Source_Cycle_Release +\n"
        "  theories\n    Comma_Source_Entry_Release\n"
        "session Comma_Audit_Only in audit = HOL +\n"
        "  theories\n    Audit\n"
    )

    def audited_theory(name: str, imports: str, body: str = "") -> str:
        safe = f"{name.lower()}_safe"
        return (
            f"theory {name} imports {imports} begin\n"
            f'lemma {safe}: "True" by simp\n'
            f"ML \\<open>val _ = if null (Thm_Deps.all_oracles @{{thms {safe}}}) "
            f'then () else error "oracle";\\<close>\n'
            f"{body}end\n"
        )

    resource_name = "renamed_action_resource.ML"
    (b1 / "B1.thy").write_text(audited_theory("B1", "Bridge"))
    production_ml_file = f'ML_file "{resource_name}"\n' if production_compiler else ""
    (b1 / "Bridge.thy").write_text(
        audited_theory("Bridge", "Main", production_ml_file + bridge_body)
    )
    future_body = (
        "".join(
            f'lemma {name}: "True" by simp\n'
            for name in index.comma_release_authorities()
        )
        if symbolic_authority
        else ""
    )
    (future / "Future.thy").write_text(
        audited_theory("Future", future_imports, future_body)
    )
    (entry / "Comma_Source_Entry_Release.thy").write_text(
        audited_theory(
            "Comma_Source_Entry_Release",
            "Future",
            'theorem comma_source_entry_release_checked: "True" by simp\n',
        )
    )
    audit_ml_file = 'ML_file "audit_action_resource.ML"\n' if audit_compiler else ""
    (audit / "Audit.thy").write_text(
        audited_theory("Audit", "Main", audit_ml_file + audit_theory_body)
    )

    action_source = """
fun compile_program frame memo active env key program source =
  let
    val canonical_env = canonical_environment period env
    val cache_key = (key,canonical_env)
  in
    case Compiler_Table.lookup (!memo) cache_key of
      NONE =>
        let
          val child_states = map (fn child_env =>
            compile_program frame memo active child_env key program source) child_envs
          val theorem = #certify certify_state context child_states
        in theorem end
    | SOME state => state
  end
"""
    safe_source = "val action_metadata = 1\n"
    production_source = production_source_override or action_source
    (b1 / resource_name).write_text(
        production_source if production_compiler else safe_source
    )
    (audit / "audit_action_resource.ML").write_text(
        action_source if audit_compiler else safe_source
    )

    monkeypatch.setattr(
        index,
        "_COMMA_RELEASE_AUTHORITIES",
        {
            name: ("Future", "Comma_Source_Cycle_Release")
            for name in index.comma_release_authorities()
        },
    )
    monkeypatch.setattr(index, "ROOT", root)
    monkeypatch.setattr(index, "ISABELLE", proof_root)


def test_release_audit_follows_indirect_imports_and_renamed_ml_resources(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    _release_owner_fixture(
        tmp_path,
        monkeypatch,
        production_compiler=True,
        audit_compiler=False,
    )

    gate = index.build_index()["comma_release_owner"]
    gate = string_keyed_mapping(gate)
    assert gate is not None
    assert gate["status"] == "FAIL"
    violations = gate["violations"]
    assert _strings(violations)
    assert any(
        "renamed_action_resource.ML" in item
        and "recursive environment-keyed action states" in item
        for item in violations
    )


def test_future_release_audit_includes_resources_from_parent_session(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    _release_owner_fixture(
        tmp_path,
        monkeypatch,
        production_compiler=True,
        audit_compiler=False,
        future_imports="Main",
    )

    gate = index.build_index()["comma_release_owner"]
    gate = string_keyed_mapping(gate)
    assert gate is not None
    reports = gate["roots"]
    typed_reports = _records(reports)
    assert typed_reports is not None
    future = next(
        report
        for report in typed_reports
        if report["root"] == "Comma_Source_Cycle_Release"
    )
    assert future["status"] == "FAIL"
    resources = future["ml_resources"]
    assert _strings(resources)
    assert any(item.endswith("renamed_action_resource.ML") for item in resources)


def test_release_audit_requires_the_scoped_entry_authority(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    _release_owner_fixture(
        tmp_path, monkeypatch, production_compiler=False, audit_compiler=False
    )
    theory = (
        isabelle_root(tmp_path) / "families/comma/entry/Comma_Source_Entry_Release.thy"
    )
    theory.write_text(
        theory.read_text().replace("comma_source_entry_release_checked", "foreign")
    )
    gate = string_keyed_mapping(index.build_index()["comma_release_owner"])
    assert gate is not None and gate["status"] == "FAIL"
    violations = gate["violations"]
    assert _strings(violations)
    assert any(
        "comma_source_entry_release_checked: missing concrete authority" in row
        for row in violations
    )


def test_release_audit_allows_the_same_compiler_in_unreached_audit_session(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    _release_owner_fixture(
        tmp_path,
        monkeypatch,
        production_compiler=False,
        audit_compiler=True,
    )

    gate = index.build_index()["comma_release_owner"]
    gate = string_keyed_mapping(gate)
    assert gate is not None
    assert gate["status"] == "PASS"
    reports = gate["roots"]
    typed_reports = _records(reports)
    assert typed_reports is not None
    for report in typed_reports:
        resources = report["ml_resources"]
        assert _strings(resources)
        assert not any(item.endswith("audit_action_resource.ML") for item in resources)


def test_release_audit_ignores_full_operation_signature_in_comments_and_strings(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    signature = r"""
fun compile_program frame memo active env key program source =
  let
    val canonical_env = canonical_environment period env
    val cache_key = (key,canonical_env)
  in
    case Compiler_Table.lookup (!memo) cache_key of
      NONE =>
        let
          val child_states = map (fn child_env =>
            compile_program frame memo active child_env key program source) child_envs
          val theorem = #certify certify_state context child_states
        in theorem end
    | SOME state => state
  end
"""
    quoted_signature = signature.replace('"', r"\"").replace("\n", " ")
    hidden_source = f'(*{signature}*)\nval documentation = "{quoted_signature}";\n'
    _release_owner_fixture(
        tmp_path,
        monkeypatch,
        production_compiler=True,
        audit_compiler=False,
        production_source_override=hidden_source,
    )

    gate = index.build_index()["comma_release_owner"]
    gate = string_keyed_mapping(gate)
    assert gate is not None
    assert gate["status"] == "PASS"


@pytest.mark.parametrize(
    "loader",
    [
        'use "nested.ML"',
        'PolyML.use "nested.ML"',
        "ML_Compiler.eval_file path context",
        "Thy_Info.use_theories options theories",
    ],
)
@pytest.mark.parametrize("in_theory", (False, True))
def test_release_audit_rejects_untracked_dynamic_ml_loading(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, loader: str, in_theory: bool
) -> None:
    _release_owner_fixture(
        tmp_path,
        monkeypatch,
        production_compiler=not in_theory,
        audit_compiler=False,
        production_source_override=f"val _ = {loader}\n",
        bridge_body=f"ML \\<open>val _ = {loader}\\<close>\n" if in_theory else "",
    )

    gate = string_keyed_mapping(index.build_index()["comma_release_owner"])
    assert gate is not None
    assert gate["status"] == "FAIL"
    violations = gate["violations"]
    assert _strings(violations)
    assert any("dynamic ML loading" in item for item in violations)


def test_release_audit_ignores_dynamic_loader_text_in_comments_and_strings(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    _release_owner_fixture(
        tmp_path,
        monkeypatch,
        production_compiler=True,
        audit_compiler=False,
        production_source_override=(
            '(* PolyML.use "nested.ML" *)\n'
            'val documentation = "ML_Compiler.eval_file path context"\n'
        ),
        bridge_body=(
            'ML \\<open>(* use "nested.ML" *) '
            'val documentation = "Thy_Info.use_thys options theories"\\<close>\n'
        ),
    )
    gate = string_keyed_mapping(index.build_index()["comma_release_owner"])
    assert gate is not None
    assert gate["status"] == "PASS"


@pytest.mark.parametrize(
    "legacy_authority",
    (
        "comma_c1_physical_occurrence",
        "comma_c1_fixed_sector_occurrence_path",
        "comma_c1_fixed_sector_powered_occurrence_path",
        "comma_c1_near_chart_prefix_refinement",
        "comma_fused_entry_prefix_consumer",
    ),
)
def test_release_audit_rejects_c1_occurrence_replay_authority(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, legacy_authority: str
) -> None:
    _release_owner_fixture(
        tmp_path,
        monkeypatch,
        production_compiler=False,
        audit_compiler=False,
        bridge_body=f'definition uses_legacy where "uses_legacy = {legacy_authority}"\n',
    )
    gate = string_keyed_mapping(index.build_index()["comma_release_owner"])
    assert gate is not None
    assert gate["status"] == "FAIL"
    violations = gate["violations"]
    assert _strings(violations)
    assert any(legacy_authority in item for item in violations)


def test_release_audit_allows_c1_phase_arithmetic(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    _release_owner_fixture(
        tmp_path,
        monkeypatch,
        production_compiler=False,
        audit_compiler=False,
        bridge_body='definition phase where "phase = comma_c1_phase_of x"\n',
    )
    gate = string_keyed_mapping(index.build_index()["comma_release_owner"])
    assert gate is not None
    assert gate["status"] == "PASS"


def test_release_audit_finds_retired_rank_selected_runtime_entry_points(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    _release_owner_fixture(
        tmp_path, monkeypatch, production_compiler=False, audit_compiler=False
    )
    runtime = tmp_path / "src/number_compiler/sequences/comma/renamed.py"
    runtime.parent.mkdir(parents=True)
    runtime.write_text(
        "class Provider:\n"
        "    def select_unique_unranked_child(self):\n"
        "        return None\n"
        "def caller(provider):\n"
        "    return provider.select_unique_unranked_child()\n"
    )
    gate = string_keyed_mapping(index.build_index()["comma_release_owner"])
    assert gate is not None
    assert gate["status"] == "FAIL"
    violations = gate["violations"]
    assert _strings(violations)
    assert len([item for item in violations if "rank-selected child" in item]) == 2

    runtime.write_text('description = "select_unique_unranked_child"\n')
    gate = string_keyed_mapping(index.build_index()["comma_release_owner"])
    assert gate is not None
    assert gate["status"] == "PASS"


@pytest.mark.parametrize("reachable", (False, True))
def test_release_audit_requires_priority_replay_to_stay_outside_production(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, reachable: bool
) -> None:
    replay_owner = "structure Comma_CRT_MDD_Multiway_Replay = struct end\n"
    _release_owner_fixture(
        tmp_path,
        monkeypatch,
        production_compiler=True,
        audit_compiler=True,
        production_source_override=(
            replay_owner
            if reachable
            else f'val documentation = "{replay_owner.strip()}"\n'
        ),
    )
    audit = isabelle_root(tmp_path) / "families/comma/audit/audit_action_resource.ML"
    audit.write_text(replay_owner)

    gate = string_keyed_mapping(index.build_index()["comma_release_owner"])
    assert gate is not None
    assert gate["status"] == ("FAIL" if reachable else "PASS")
    violations = gate["violations"]
    assert _strings(violations)
    if reachable:
        assert len(violations) == 2
        assert {item.split(":", 1)[0] for item in violations} == {
            "Comma_Source_Cycle_Release",
            "Comma_Source_Entry_Release",
        }
        assert all("recursive CRT priority proof replay" in item for item in violations)
    else:
        assert not violations


@pytest.mark.parametrize("reachable", (False, True))
def test_symbolic_release_rejects_legacy_authority_through_theory_import(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, reachable: bool
) -> None:
    legacy = 'lemma comma_frontier_m204_bellman_native: "True" by simp\n'
    _release_owner_fixture(
        tmp_path,
        monkeypatch,
        production_compiler=False,
        audit_compiler=False,
        audit_theory_body=legacy if not reachable else "",
    )
    if reachable:
        comma = isabelle_root(tmp_path) / "families/comma"
        bridge = comma / "b1/Bridge.thy"
        bridge.write_text(
            bridge.read_text().replace("imports Main", "imports Imported_Proof")
        )
        imported = (comma / "audit/Audit.thy").read_text()
        (comma / "b1/Imported_Proof.thy").write_text(
            imported.replace("theory Audit", "theory Imported_Proof")
            .replace("audit_safe", "imported_safe")
            .removesuffix("end\n")
            + legacy
            + "end\n"
        )
    gate = string_keyed_mapping(index.build_index()["comma_release_owner"])
    assert gate is not None
    assert gate["status"] == ("FAIL" if reachable else "PASS")
    violations = gate["violations"]
    assert _strings(violations)
    assert (
        any("Imported_Proof: retired release authority" in item for item in violations)
        == reachable
    )


def test_symbolic_release_rejects_wrapped_rank_and_writer_dependencies(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    _release_owner_fixture(
        tmp_path,
        monkeypatch,
        production_compiler=True,
        audit_compiler=False,
        production_source_override=(
            "fun renamed_owner ctxt = Proof_Context.get_thm ctxt "
            '"comma_future_m204_rank_native"\n'
        ),
        bridge_body=(
            "lemmas renamed_writer = comma_python_first_terminal_walk_result_unique\n"
            "text \\<open>Retired history: comma_finite_macro\\<close>\n"
        ),
    )
    gate = string_keyed_mapping(index.build_index()["comma_release_owner"])
    assert gate is not None
    violations = gate["violations"]
    assert _strings(violations)
    assert any("comma_future_m204_rank_native" in item for item in violations)
    assert any("comma_python_first_terminal_walk" in item for item in violations)
    assert not any("comma_finite_macro" in item for item in violations)


def test_symbolic_release_requires_concrete_authorities_in_production(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    _release_owner_fixture(
        tmp_path,
        monkeypatch,
        production_compiler=False,
        audit_compiler=False,
        symbolic_authority=False,
        audit_theory_body='lemma comma_source_cycle_compiled_writer_checked: "True" by simp\n',
    )
    gate = string_keyed_mapping(index.build_index()["comma_release_owner"])
    assert gate is not None
    assert gate["status"] == "FAIL"
    violations = gate["violations"]
    assert _strings(violations)
    assert any(
        "comma_source_cycle_compiled_writer_checked: missing concrete authority in Future"
        in item
        for item in violations
    )


def test_symbolic_release_recognizes_checked_ml_publication_bindings(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    notes = "".join(
        f'val (_,lthy) = Local_Theory.note ((Binding.name "{name}",[]),[fact]) lthy\n'
        for name in index.comma_release_authorities()
    )
    _release_owner_fixture(
        tmp_path,
        monkeypatch,
        production_compiler=True,
        audit_compiler=False,
        symbolic_authority=False,
        production_source_override=notes,
        bridge_body=(
            'ML \\<open>val retired = ["comma_frontier_m204_bellman_native"]\\<close>\n'
        ),
    )
    monkeypatch.setattr(
        index,
        "_COMMA_RELEASE_AUTHORITIES",
        {
            name: ("Bridge", "Comma_Fixture_Parent")
            for name in index.comma_release_authorities()
        },
    )
    gate = string_keyed_mapping(index.build_index()["comma_release_owner"])
    assert gate is not None
    assert gate["status"] == "PASS"


@pytest.mark.validation
def test_production_proof_index_summary_is_built_once_per_session(
    request: pytest.FixtureRequest,
) -> None:
    first = request.getfixturevalue("production_proof_index_summary")
    second = request.getfixturevalue("production_proof_index_summary")
    assert first is second


@pytest.mark.validation
def test_production_comma_release_uses_only_symbolic_authority(
    production_proof_index_summary: tuple[int, str, tuple[str, ...]],
) -> None:
    _schema, status, violations = production_proof_index_summary
    assert status == "PASS", violations
