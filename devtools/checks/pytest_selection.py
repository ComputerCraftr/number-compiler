"""Select the supported pytest suites and canonical P0 owners."""

from __future__ import annotations

from devtools.checks.pytest_commands import EXHAUSTIVE_MARK, RELEASE_MARK, UNIT_MARK
from devtools.checks.test_run_evidence import minimal_selectors

# Canonical P0 owners. Runtime gates live with their family or shared runtime,
# while theorem/release obligations retain their proof-owner modules.
P0 = (
    "tests/validation/proofs/test_comma_cli_release.py",
    "tests/sequences/collatz/execution/test_source_image_runtime.py",
    "tests/sequences/reverse_add/execution/test_source_image_runtime.py",
    "tests/validation/runtime/test_cross_family_runtime_reporting.py",
    "tests/hashlife/observation/test_runtime_reporting.py",
    "tests/validation/proofs/test_antihydra_release.py",
    "tests/validation/proofs/test_family_digit_cylinder_cutover.py",
    "tests/validation/proofs/test_reverse_generic_range_constructor.py",
    "tests/validation/proofs/test_reverse_temporal_publisher_cutover.py",
    "tests/validation/proofs/test_shadow_jet_primality_release.py",
    "tests/validation/proofs/reverse_add/test_symbolic_primitive_alphabet.py",
    "tests/validation/research/collatz/test_harmonic_ports.py",
)


def pytest_selection(
    suite: str, selectors: tuple[str, ...], *, unit_only: bool = False
) -> tuple[tuple[str, ...], str]:
    if unit_only and suite != "unit":
        raise ValueError("--unit-only requires --suite unit")
    if suite == "exhaustive":
        return minimal_selectors(selectors) or ("tests",), EXHAUSTIVE_MARK
    if selectors:
        if suite == "all":
            raise ValueError("--select cannot narrow the full --suite all run")
        if suite == "p0":
            allowed = set(P0)
            if any(selector.split("::", 1)[0] not in allowed for selector in selectors):
                raise ValueError(
                    "P0 selections must remain within the canonical P0 files"
                )
        return minimal_selectors(selectors), UNIT_MARK if unit_only else ""
    if suite == "p0":
        return P0, ""
    mark = UNIT_MARK if suite == "unit" else RELEASE_MARK if suite == "all" else ""
    return ("tests",), mark
