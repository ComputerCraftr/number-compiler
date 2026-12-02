"""Factored quotient evidence reaches the ordinary theorem consumers."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path
from typing import Literal

import pytest

from devtools.checks.installed_environment import installed_environment
from number_compiler.api.sequence_compiler import CanonicalSequenceCompiler
from number_compiler.sequences.power_numbers import factored_quotient
from tests.support.installed_wheel_fixture import (
    console_command,
    installed_interpreter,
    module_command,
)


@pytest.mark.parametrize("factor_first", [False, True])
def test_receipt_survives_both_demand_orders(
    factor_first: bool, monkeypatch: pytest.MonkeyPatch
) -> None:
    compiler = CanonicalSequenceCompiler()
    initial = compiler.resolve_special_theorem(
        "mersenne", 47, collect_etale_factor=factor_first
    )
    evidence = initial.quotient_factor
    assert evidence is not None and evidence.factor == 2351
    assert evidence.cofactor * 2351 == (1 << 47) - 1

    def forbidden(*_args: object, **_kwargs: object) -> None:
        pytest.fail("reacquired the already issued quotient factor")

    monkeypatch.setattr(factored_quotient, "mersenne_factored_quotient", forbidden)
    following = compiler.resolve_special_theorem(
        "mersenne", 47, collect_etale_factor=not factor_first, max_factor_products=0
    )
    assert following.quotient_factor is evidence
    assert following.factor_query_status == (
        "not-requested" if factor_first else "available"
    )


def test_quotient_resolver_uses_one_budgeted_source_grammar(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    original = factored_quotient.mersenne_factored_quotient
    calls: list[int] = []

    def counted(
        exponent: int, **kwargs: int
    ) -> factored_quotient.FactoredQuotient | None:
        calls.append(exponent)
        return original(exponent, **kwargs)

    monkeypatch.setattr(factored_quotient, "mersenne_factored_quotient", counted)
    result = CanonicalSequenceCompiler().resolve_special_theorem("mersenne", 127)
    assert result.parameter == 127 and calls == [127]
    assert result.quotient_factor is None


def test_resolver_rejects_changed_quotient_receipt(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    altered = factored_quotient.mersenne_factored_quotient(47)
    assert altered is not None
    object.__setattr__(altered, "cofactor", altered.cofactor + 1)

    def changed_receipt(*_args: object, **_kwargs: object) -> object:
        return altered

    monkeypatch.setattr(
        factored_quotient, "mersenne_factored_quotient", changed_receipt
    )
    with pytest.raises(ValueError, match="changed or is foreign"):
        CanonicalSequenceCompiler().resolve_special_theorem("mersenne", 47)


@pytest.mark.validation
@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_quotient_decision_and_cofactor(
    mode: Literal["native", "pure"], tmp_path: Path
) -> None:
    interpreter = installed_interpreter(mode)
    for entry, family, parameter, expected_factor, candidate in (
        (console_command, "fermat", 12, 114689, (1 << 4096) + 1),
        (module_command, "mersenne", 79, 2687, (1 << 79) - 1),
    ):
        process = subprocess.run(
            entry(
                interpreter,
                family,
                "--nth",
                str(parameter),
                "--no-value",
                "--info",
                "number-theory.primality",
                "--info",
                "number-theory.factor",
                "--format",
                "json",
            ),
            cwd=tmp_path,
            env=installed_environment(),
            capture_output=True,
            text=True,
            check=True,
            timeout=15,
        )
        info = json.loads(process.stdout)["info"]
        primality, factor = (
            info["number-theory.primality"],
            info["number-theory.factor"],
        )
        assert primality["status"] == "composite"
        assert factor["status"] == "available"
        assert factor["factor_proof"] == f"{family}-factored-quotient"
        assert factor["factor_witness"] == expected_factor
        receipt = factor["factored_quotient"]
        assert receipt == primality["factored_quotient"]
        assert receipt["family"] == family and receipt["parameter"] == parameter
        cofactor = receipt["cofactor"]
        if isinstance(cofactor, str):
            cofactor = int(cofactor, 0)
        assert expected_factor * cofactor == candidate
        assert receipt["products"] > 0
        assert "etale_ring_multiplications" not in factor
