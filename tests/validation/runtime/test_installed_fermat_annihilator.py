"""A fresh wheel resolves F6 through its source-bound theorem demand."""

import json
import os
import subprocess

import pytest

from devtools.checks.installed_environment import installed_environment
from tests.support.installed_wheel_fixture import console_command


@pytest.mark.validation
@pytest.mark.parametrize(
    "variable",
    ("NUMBER_COMPILER_INSTALLED_PYTHON", "NUMBER_COMPILER_INSTALLED_PURE_PYTHON"),
)
def test_installed_fermat_six_primality(variable: str) -> None:
    python = os.environ.get(variable)
    if python is None:
        pytest.skip("requires a fresh installed wheel")
    result = subprocess.run(
        console_command(
            python,
            "fermat",
            "--nth",
            "6",
            "--no-value",
            "--info",
            "number-theory.primality",
            "--info",
            "metrics",
            "--format",
            "json",
        ),
        env=installed_environment(),
        capture_output=True,
        text=True,
        check=True,
        timeout=30,
    )
    report = json.loads(result.stdout)
    assert report["value"] is None
    descriptors = report["info"]["metrics"]
    assert descriptors["schema_version"] == 9
    for obsolete in (
        "raw_squarings",
        "raw_squarings_scope",
        "construction_steps",
        "execution_metrics",
    ):
        assert obsolete not in descriptors
    packet = report["info"]["number-theory.primality"]
    assert packet["theorem_report_version"] == 3
    assert "etale_ring_multiplications" not in packet
    certificate = packet["certificate"]
    assert certificate["certificate_report_version"] == 3
    assert certificate["specialization_raw_squarings"] == 17
    assert certificate["certificate_squaring_scope"] == (
        "explicit-projected-root-and-ratio-checks; modular-pow-internals-excluded"
    )
    for retired in (
        "construction_states",
        "carrier_states_enumerated",
        "character_queries",
    ):
        assert retired not in certificate
    assert packet["status"] == "composite"
    assert packet["method"] == "fermat-joint-9-over-5-character"
    assert packet["factor_witness"] is None
