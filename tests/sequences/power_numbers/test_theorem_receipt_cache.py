"""Cached theorem receipts retain authority across projection demands."""

from __future__ import annotations

from dataclasses import replace
from unittest.mock import patch

import pytest

from number_compiler.api.sequence_compiler import CanonicalSequenceCompiler
from number_compiler.projection.output_quotient import SpecialSourceGuard
from number_compiler.sequences.power_numbers import factored_quotient, theorem_query
from tests.support.private_attributes import private_test_attribute


@pytest.mark.parametrize("index", (13, 47))
@pytest.mark.parametrize("projection_first", (False, True))
def test_projection_views_preserve_the_checked_source(
    index: int, projection_first: bool, monkeypatch: pytest.MonkeyPatch
) -> None:
    compiler = CanonicalSequenceCompiler()
    first = compiler.resolve_special_theorem(
        "mersenne", index, use_factor_projection=projection_first, factor_limit=100
    )
    assert first.primality is not None
    assert (first.factored_projection is not None) is projection_first
    if index == 47:
        assert first.quotient_factor is not None and first.factor_witness == 2351
    else:
        assert first.primality.status == "prime"

    def forbidden(*_args: object, **_kwargs: object) -> None:
        pytest.fail("a checked theorem receipt was reacquired")

    monkeypatch.setattr(theorem_query, "resolve_special_theorem", forbidden)
    monkeypatch.setattr(factored_quotient, "mersenne_factored_quotient", forbidden)
    second = compiler.resolve_special_theorem(
        "mersenne", index, use_factor_projection=not projection_first, factor_limit=100
    )
    assert second.primality is first.primality
    assert second.quotient_factor is first.quotient_factor
    assert (second.factored_projection is not None) is (not projection_first)
    noop = compiler.resolve_special_theorem(
        "mersenne", index, use_factor_projection=True, factor_limit=0
    )
    assert noop.primality is first.primality
    assert noop.quotient_factor is first.quotient_factor
    assert noop.factored_projection is None
    factor = compiler.resolve_special_theorem(
        "mersenne",
        index,
        collect_etale_factor=True,
        max_factor_products=0,
        use_factor_projection=True,
        factor_limit=100,
    )
    assert factor.primality is first.primality
    assert factor.factored_projection is not None
    if index == 47:
        assert factor.quotient_factor is first.quotient_factor
        assert (
            factor.factor_witness == 2351 and factor.factor_query_status == "available"
        )
    else:
        assert (
            factor.factor_witness is None
            and factor.factor_query_status == "not-applicable"
        )


@pytest.mark.parametrize("projection_first", (False, True))
def test_factor_witness_does_not_alias_projection_or_terminal_policy(
    projection_first: bool,
) -> None:
    compiler = CanonicalSequenceCompiler()
    first = compiler.resolve_special_theorem(
        "mersenne",
        47,
        collect_etale_factor=True,
        use_factor_projection=projection_first,
        factor_limit=100,
    )
    with patch.object(
        theorem_query,
        "_factored_projection",
        wraps=private_test_attribute(theorem_query, "_factored_projection"),
    ) as acquire_projection:
        second = compiler.resolve_special_theorem(
            "mersenne",
            47,
            collect_etale_factor=True,
            max_factor_products=0,
            use_factor_projection=not projection_first,
            factor_limit=100,
        )
    assert acquire_projection.call_count == (0 if projection_first else 1)
    assert first.quotient_factor is second.quotient_factor
    assert (first.factored_projection is not None) is projection_first
    assert (second.factored_projection is not None) is (not projection_first)
    no_terminal = compiler.resolve_special_theorem(
        "mersenne",
        47,
        use_terminal_certificate=False,
    )
    assert no_terminal.primality is None and no_terminal.quotient_factor is None
    assert no_terminal.factor_witness is None


def test_insufficient_factor_budget_can_be_retried_without_faking_acquisition(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    compiler = CanonicalSequenceCompiler()
    original = factored_quotient.mersenne_factored_quotient
    calls: list[int] = []

    def counted(
        exponent: int, **kwargs: int
    ) -> factored_quotient.FactoredQuotient | None:
        calls.append(kwargs["max_products"])
        return original(exponent, **kwargs)

    monkeypatch.setattr(factored_quotient, "mersenne_factored_quotient", counted)
    refused = compiler.resolve_special_theorem(
        "mersenne", 233, collect_etale_factor=True, max_factor_products=0
    )
    assert refused.factor_witness is None and refused.quotient_factor is None
    assert refused.factor_query_status == "product-budget-exceeded"
    issued = compiler.resolve_special_theorem(
        "mersenne", 233, collect_etale_factor=True, max_factor_products=4096
    )
    assert issued.factor_witness == 1399 and issued.quotient_factor is not None
    assert issued.quotient_factor.products > 0 and calls == [0, 4096]
    reused = compiler.resolve_special_theorem(
        "mersenne", 233, collect_etale_factor=True, max_factor_products=0
    )
    assert reused.quotient_factor is issued.quotient_factor
    assert calls == [0, 4096]
    with pytest.raises(ValueError, match="candidate exceeds"):
        compiler.resolve_special_theorem("mersenne", 233, max_candidate_bits=232)


def test_cached_receipt_rejects_mutation_and_foreign_source() -> None:
    compiler = CanonicalSequenceCompiler()
    first = compiler.resolve_special_theorem("mersenne", 47)
    assert first.quotient_factor is not None
    object.__setattr__(first.quotient_factor, "factor", 7)
    with pytest.raises(ValueError, match="changed or is foreign"):
        compiler.resolve_special_theorem(
            "mersenne", 47, factor_limit=0, use_factor_projection=True
        )

    compiler = CanonicalSequenceCompiler()
    first = compiler.resolve_special_theorem("mersenne", 47)
    key = ("mersenne", 47, 0, False, True, False, 0)
    cache = private_test_attribute(compiler, "_theorem_cache")
    put = private_test_attribute(cache, "__setitem__")
    assert callable(put)
    put(
        key,
        replace(
            first, source_guard=SpecialSourceGuard("mersenne", 79, True, "foreign")
        ),
    )
    with pytest.raises(ValueError, match="another source"):
        compiler.resolve_special_theorem("mersenne", 47)


@pytest.mark.parametrize("index,limit,expected", [(11, 23, 23), (23, 47, 47)])
def test_terminal_disabled_projection_still_issues_its_own_factor(
    index: int, limit: int, expected: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    compiler = CanonicalSequenceCompiler()
    first = compiler.resolve_special_theorem("mersenne", index)
    assert first.primality is not None

    def forbidden(*_args: object, **_kwargs: object) -> None:
        pytest.fail("terminal-disabled projection reopened a theorem constructor")

    monkeypatch.setattr(theorem_query, "resolve_special_theorem", forbidden)
    result = compiler.resolve_special_theorem(
        "mersenne",
        index,
        use_terminal_certificate=False,
        use_factor_projection=True,
        factor_limit=limit,
    )
    assert result.factored_projection is not None
    assert result.primality is None and result.quotient_factor is None
    assert result.projection_method == "factored_digit_witness"
    assert result.factor_witness == expected
    assert ((1 << index) - 1) % expected == 0


def test_projection_factor_enriches_cached_character_certificate() -> None:
    compiler = CanonicalSequenceCompiler()
    original = compiler.resolve_special_theorem("mersenne", 11)
    projected = compiler.resolve_special_theorem(
        "mersenne", 11, use_factor_projection=True, factor_limit=23
    )
    assert projected.primality is original.primality
    assert projected.factored_projection is not None
    assert projected.factored_projection.small_factor_witness == 23
    assert projected.factor_witness == 23
    assert projected.projection_method == original.projection_method


def test_cold_projected_factor_survives_without_projection() -> None:
    compiler = CanonicalSequenceCompiler()
    projected = compiler.resolve_special_theorem(
        "mersenne", 47, use_factor_projection=True, factor_limit=2351
    )
    assert projected.factor_witness == 2351 and projected.primality is None
    plain = compiler.resolve_special_theorem("mersenne", 47)
    assert plain.factor_witness == 2351 and plain.factored_projection is None
    assert plain.projection_method == "factored_digit_witness"
    object.__setattr__(plain, "factor_witness", 7)
    with pytest.raises(ValueError, match="cached projected factor"):
        compiler.resolve_special_theorem("mersenne", 47)


def test_new_independent_support_is_not_shadowed_by_an_older_factor() -> None:
    compiler = CanonicalSequenceCompiler()
    first = compiler.resolve_special_theorem("mersenne", 47, collect_etale_factor=True)
    assert first.factor_witness == 2351
    modulus = (1 << 47) - 1
    other = modulus // 2351
    compiler.pullback_special_defect("mersenne", 47, modulus, other, method="test")
    updated = compiler.resolve_special_theorem(
        "mersenne", 47, collect_etale_factor=True, max_factor_products=0
    )
    assert updated.factor_witness == other
    assert updated.projection_method == "pulled-back-support-defect"
    state_for = private_test_attribute(compiler, "_special_constraint_state")
    assert callable(state_for)
    state: object = state_for("mersenne", 47)
    assert private_test_attribute(state, "support_gcd") == other
