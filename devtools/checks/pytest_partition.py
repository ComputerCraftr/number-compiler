"""Pytest collection and worker-side validation for the release test plan."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

COLLECTION_OPTION = "--release-collection"
SHARD_OPTION = "--release-shard"
SHARD_MODE_ENV = "NUMBER_COMPILER_PYTEST_SHARD_MODE"

# Preserve isolation for real watchdog probes, process cleanup and benchmark
# measurements. Repository checks using private fixture roots can overlap.
SERIAL_PREFIX = "tests/repository/test_process_guard"
SERIAL_FILES = frozenset(
    {
        "tests/performance/test_causal_tile_growth_probe.py",
        "tests/performance/test_cli_startup.py",
        "tests/performance/test_field_image_growth_probe.py",
        "tests/performance/test_nth_projection_bench.py",
        "tests/performance/test_pair_grammar_growth_reporting.py",
        "tests/performance/test_successor_congruence_probe.py",
        "tests/performance/test_tile_projection_accounting.py",
        "tests/repository/test_validation_policy.py",
        "tests/repository/test_parallel_release.py",
        "tests/repository/test_isabelle_proof_progress.py",
        "tests/repository/test_isabelle_session_watchdog.py",
    }
)


# These modules use fresh contexts per case, or launch an isolated installed
# interpreter per case. Their checks require no shared file-level setup.
INDEPENDENT_CASE_FILES = frozenset(
    {
        "tests/validation/proofs/test_block_power.py",
        "tests/validation/reversal/test_parent_relative_installed.py",
        "tests/validation/proofs/reverse_add/test_factored_carrier_exhaustive.py",
        "tests/validation/proofs/reverse_add/test_threshold_geometry_exhaustive.py",
    }
)

_SHARED_PROOF_INDEX_NODES = frozenset(
    {
        "tests/repository/test_comma_release_owner.py::"
        "test_production_proof_index_summary_is_built_once_per_session",
        "tests/repository/test_comma_release_owner.py::"
        "test_production_comma_release_uses_only_symbolic_authority",
        "tests/repository/test_isabelle_proof_index.py::"
        "test_registered_proof_inventory_is_consistent",
    }
)
_SHARED_PROOF_INDEX_KEY = "shared-production-proof-index"

_INDEPENDENT_C0_INSTALLED = (
    "tests/validation/reversal/test_installed_c0_pointed_aperture.py::"
    "test_installed_c0_pointed_aperture["
)

# These parametrizations launch a fresh installed interpreter per case and
# use only per-test temporary directories. Keep future cases in their files
# grouped until they have been reviewed separately.
_INDEPENDENT_INSTALLED_REVERSE = (
    "tests/validation/reversal/test_installed_double_packed_band.py::"
    "test_installed_packed_suffix_band[",
    "tests/validation/reversal/test_installed_native_residual_conformance.py::"
    "test_installed_joined_residuals_cover_all_odd_phases[",
)

_INDEPENDENT_REVERSE_POWER = (
    "tests/arithmetic/fields/test_reverse_powered_term.py::"
    "test_binary_powered_term_is_exact_across_small_radices_and_seeds"
)
_INDEPENDENT_REVERSE_POWER_REMAINDER = (
    "tests/arithmetic/fields/test_reverse_powered_term.py::"
    "test_binary_powered_term_remaining_radices_and_seeds["
)


_SYMMETRY_FRAME = "tests/arithmetic/formula/test_symmetry_frame.py::"
_INDEPENDENT_SYMMETRY_NODES = frozenset(
    {
        _SYMMETRY_FRAME
        + "test_symmetry_projection_is_inversion_fixed_and_removes_even_edge_factor",
        _SYMMETRY_FRAME
        + "test_one_step_reverse_add_is_exact_in_the_reversal_fixed_frame_randomized",
    }
)
_INDEPENDENT_SYMMETRY_PREFIXES = (
    _SYMMETRY_FRAME + "test_symmetry_projection_other_bases[",
    _SYMMETRY_FRAME + "test_one_step_reverse_add_other_bases[",
)


def assignment_key(node: str) -> str:
    file = node.partition("::")[0]
    if node in _SHARED_PROOF_INDEX_NODES:
        return _SHARED_PROOF_INDEX_KEY
    if (
        file in INDEPENDENT_CASE_FILES
        or node.startswith(_INDEPENDENT_C0_INSTALLED)
        or node.startswith(_INDEPENDENT_INSTALLED_REVERSE)
        or node == _INDEPENDENT_REVERSE_POWER
        or node.startswith(_INDEPENDENT_REVERSE_POWER_REMAINDER)
        or node in _INDEPENDENT_SYMMETRY_NODES
        or node.startswith(_INDEPENDENT_SYMMETRY_PREFIXES)
    ):
        return node
    return file


def takes_serial_lane(item: pytest.Item) -> bool:
    file = item.nodeid.partition("::")[0]
    return (
        file.startswith(SERIAL_PREFIX)
        or file in SERIAL_FILES
        or item.get_closest_marker("serial") is not None
    )


def pytest_addoption(parser: pytest.Parser) -> None:
    parser.addoption(COLLECTION_OPTION, type=Path)
    parser.addoption(SHARD_OPTION, type=Path)


def _file(item: pytest.Item) -> str:
    return item.nodeid.partition("::")[0]


def _serial_files(items: list[pytest.Item]) -> set[str]:
    return {_file(item) for item in items if takes_serial_lane(item)}


@pytest.hookimpl(tryfirst=True)
def pytest_collection_finish(session: pytest.Session) -> None:
    collection = session.config.getoption(COLLECTION_OPTION)
    shard = session.config.getoption(SHARD_OPTION)
    if collection is not None:
        if shard is not None or not session.config.getoption("collectonly"):
            raise pytest.UsageError(
                "authoritative collection requires collect-only mode"
            )
        if collection.parent.parent.name == "unit-workers":
            native = [
                item.nodeid
                for item in session.items
                if item.get_closest_marker("requires_native") is not None
            ]
            with collection.with_name("requires-native.json").open(
                "x", encoding="utf-8"
            ) as output:
                json.dump(native, output)
        serial_files = _serial_files(session.items)
        with collection.open("x", encoding="utf-8") as stream:
            json.dump(
                [[item.nodeid, _file(item) in serial_files] for item in session.items],
                stream,
                separators=(",", ":"),
            )
    if shard is not None:
        from devtools.checks.pytest_plan import read_nodes

        expected = read_nodes(shard)
        by_id = {item.nodeid: item for item in session.items}
        if len(by_id) != len(session.items) or any(
            node not in by_id for node, _ in expected
        ):
            raise pytest.UsageError("worker collection differs from the release plan")
        retained = [by_id.pop(node) for node, _ in expected]
        serial_files = _serial_files(retained)
        if any(
            (_file(item) in serial_files) != serial
            for item, (_, serial) in zip(retained, expected, strict=True)
        ):
            raise pytest.UsageError("worker lane differs from the release plan")
        if by_id:
            session.config.hook.pytest_deselected(items=list(by_id.values()))
        session.items[:] = retained
        session.testscollected = len(retained)
