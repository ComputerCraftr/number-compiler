"""Structural checks for retained C1 arithmetic and source helpers."""

import re

from devtools.checks.isabelle_source_analysis import extract_isabelle_declarations
from devtools.checks.isabelle_syntax import executable_text
from devtools.paths import isabelle_root, repository_root


def test_shared_selected_list_checks_nested_extent_before_memo_lookup() -> None:
    root = isabelle_root(repository_root())
    path = (
        root
        / "families/comma/shared/arithmetic/comma_entry_arithmetic/selected_list_conversion.ML"
    )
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
        / "families/comma/shared/path_laws/comma_decade_residual_core"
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
    regional = core["comma_decade_summary_recurrence_sound_on_region"].body
    assert 'cases "comma_decade_control s"' in regional
    assert "source_closed[OF in_region Comma_Decade_Continue]" in regional
    canonical = core["comma_decade_summary_recurrence_sound"].body
    assert "comma_decade_summary_recurrence_sound_on_region" in canonical
    assert "comma_decade_summary_step_for" in core["comma_decade_summary_step"].body
