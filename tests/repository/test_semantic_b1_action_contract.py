"""Structural checks for retained C1 arithmetic and source helpers."""

import re

from devtools.checks.isabelle_source_analysis import extract_isabelle_declarations
from devtools.checks.isabelle_syntax import executable_text
from devtools.paths import isabelle_root, repository_root


def test_c1_normalization_consumer_uses_closed_producer_coordinates() -> None:
    owner = isabelle_root(repository_root()) / "families/comma/comma_c1_occurrence"
    source_path = owner / "Comma_C1_Source_Coefficients.thy"
    definitions = {
        item.name: item.body
        for item in extract_isabelle_declarations(source_path.read_text(), source_path)
        if item.command == "definition"
    }
    pending = [
        "comma_c1_source_raw_coefficient",
        "comma_c1_source_normalized_coefficient",
        "comma_c1_source_carry_coefficient",
    ]
    visited: set[str] = set()
    while pending:
        name = pending.pop()
        if name in visited:
            continue
        visited.add(name)
        body = definitions[name]
        # Iteration and carry summation remain valid specifications, but cannot
        # become the executable definition of a supposedly powered result.
        assert not {
            "comma_fixed_iter",
            "comma_period_displacement",
            "comma_c1_carry_wire_total",
        }.intersection(re.findall(r"\b\w+\b", body)), name
        pending.extend(
            child
            for child in definitions
            if child not in visited and re.search(rf"\b{re.escape(child)}\b", body)
        )
    assert "comma_c1_source_closed_endpoint" in visited

    morphism_path = owner / "Comma_C1_Normalization_Morphism.thy"
    declarations = {
        item.name: item.body
        for item in extract_isabelle_declarations(
            morphism_path.read_text(), morphism_path
        )
    }
    contract = declarations["comma_c1_source_mod32_carry_morphism"]
    assert "comma_c1_source_admitted C H p n" in contract
    assert "characteristic:" in contract
    assert "inverse_root:" in contract
    assert "comma_c1_source_carry_coefficient" in contract
    assert "comma_c1_carry_wire_total" not in contract
    assert "comma_c1_phase_mod32_carry_operator" in contract
    operator = declarations["comma_c1_phase_mod32_carry_operator"]
    assert "comma_c1_phase_admitted C" in operator
    assert "comma_c1_source_admitted" not in operator
    assert "headroom" not in operator
    assert "decimal_normalization_mod32_reconstruct_cut" in operator
    assert "comma_c1_source_carry_coefficient (width-1)" in operator


def test_c1_entry_packet_is_derived_before_physical_source_admission() -> None:
    owner = isabelle_root(repository_root()) / "families/comma/comma_c1_occurrence"
    path = owner / "Comma_C1_Entry_Chart_Refinement.thy"
    declarations = {
        item.name: item.body
        for item in extract_isabelle_declarations(path.read_text(), path)
    }
    packet = declarations["comma_c1_entry_euclidean_packet"]
    assert "A div P" in packet
    assert "A mod P" in packet
    assert "comma_c1_count C n" in packet
    assert "comma_finite_period_guard_bound" in packet
    assert "comma_c1_source_admitted" not in packet
    assert "comma_finite_headroom" not in packet
    assert "comma_c1_powered_entry_chart_bridge" not in packet
    count = declarations["comma_c1_powered_entry_count_closed"]
    assert "comma_c1_entry_euclidean_packet" in count
    assert "comma_c1_powered_entry_chart_bridge" not in count
    assert "comma_finite_entry_headroom_admitted" not in count


def test_shared_selected_list_checks_nested_extent_before_memo_lookup() -> None:
    root = isabelle_root(repository_root())
    path = root / "families/comma/comma_entry_arithmetic/selected_list_conversion.ML"
    source = executable_text(path.read_text(encoding="utf-8"))
    lookup = source.split("fun lookup index_context cterm =", 1)[1].split(
        "and nth index_context cterm index_conversion =", 1
    )[0]
    lookup = re.sub(r"\s+", " ", lookup)

    assert lookup.index("case in_extent index_context cterm") < lookup.index(
        "Termtab.lookup (!memo) key"
    )
    assert lookup.index("lookup index_context table_ct") < lookup.index(
        "nth index_context cterm index_conversion"
    )
    assert "Termtab.lookup (!memo) table" in source
    assert "extent_at extents depth" in source
    assert "fun make_nested" in source
    assert "literal_nested_extents depth" in source
    assert "0 <= value andalso value < extent" in source


def test_residual_summary_recurrence_uses_canonical_control() -> None:
    core_path = (
        isabelle_root(repository_root())
        / "families/comma/comma_decade_residual_core"
        / "Comma_Decade_Residual_Core.thy"
    )
    core = {
        item.name: item
        for item in extract_isabelle_declarations(
            core_path.read_text(encoding="utf-8"), core_path
        )
    }
    classifier = core["comma_decade_residual_classifier_ok"].body
    assert "comma_decade_summary_step" in classifier
    canonical = core["comma_decade_summary_recurrence_sound"].body
    assert "comma_decade_control s" in canonical
    assert "comma_decade_summary_step_for" in core["comma_decade_summary_step"].body
