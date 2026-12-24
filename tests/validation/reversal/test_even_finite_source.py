"""Finite source issuer shared by integer and marked finite inputs."""

import json
from fractions import Fraction
from types import SimpleNamespace

import pytest

from number_compiler.api.cli import main
from number_compiler.api.number_api import NumberCompiler
from number_compiler.api.query_types import (
    ThreeReverseSixTermQuery,
    TwoReverseFourteenTermQuery,
    TwoReverseSixTermQuery,
)
from number_compiler.arithmetic.contracts.family_identity import FamilyId
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.even_reverse import core, finite_h_runtime
from number_compiler.sequences.even_reverse.finite_source import (
    admit_finite_radix_source,
)


@pytest.mark.parametrize("radix,multiplier", [(6, 2), (6, 3), (14, 2)])
def test_source_first_and_packed_chart_match_scalar(
    radix: int, multiplier: int
) -> None:
    sources = (*range(300), radix**64 + 2 * radix**2, radix**63 + 2, radix**64 + 2)
    for seed in sources:
        response = admit_finite_radix_source(seed, radix, multiplier, 4096, 32)
        first = core.bounded_step(seed, radix, multiplier, 4096)
        assert response.first == first
        if response.cells is not None:
            chart = sum(
                value * (radix * radix) ** i for i, value in enumerate(response.cells)
            )
            assert chart * multiplier == first
            assert len(response.cells) <= 32
            assert response.cells[-1] and response.cells[0] % radix
        elif seed:
            assert first // multiplier >= (radix * radix) ** 32


@pytest.mark.parametrize("radix,multiplier", [(6, 2), (6, 3), (14, 2)])
def test_first_step_budget_refusal_is_identical(radix: int, multiplier: int) -> None:
    for seed in range(1, 100):
        for bits in range(1, 9):
            if seed.bit_length() > bits:
                with pytest.raises(BudgetExhausted):
                    admit_finite_radix_source(seed, radix, multiplier, bits, 32)
                continue
            try:
                first = core.bounded_step(seed, radix, multiplier, bits)
            except BudgetExhausted:
                with pytest.raises(BudgetExhausted):
                    admit_finite_radix_source(seed, radix, multiplier, bits, 32)
            else:
                assert (
                    admit_finite_radix_source(seed, radix, multiplier, bits, 32).first
                    == first
                )


@pytest.mark.parametrize(
    "family,query,radix",
    [
        (FamilyId.TWO_REVERSE_SIX, TwoReverseSixTermQuery, 6),
        (FamilyId.THREE_REVERSE_SIX, ThreeReverseSixTermQuery, 6),
        (FamilyId.TWO_REVERSE_FOURTEEN, TwoReverseFourteenTermQuery, 14),
    ],
)
def test_integer_finite_fraction_and_perfect_root_use_same_owner(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
    family: FamilyId,
    query: type,
    radix: int,
) -> None:
    calls: list[bytes] = []

    def decline(
        cells: bytes, _radix: int, _multiplier: int, _pairs: int
    ) -> tuple[bytes, int]:
        calls.append(cells)
        return cells, 0

    monkeypatch.setenv("NUMBER_COMPILER_EXPERIMENTAL_EVEN_H", "1")
    monkeypatch.setattr(
        finite_h_runtime,
        "native_module",
        lambda: SimpleNamespace(finite_even_h_batch=decline),
    )
    compiler = NumberCompiler(shared_cache=False)
    source = radix // 2
    integer = compiler.nth(query(32, seed=source), max_bits=4096)
    fraction = compiler.nth_rational_reverse(Fraction(1, 2), 32, family)
    root = compiler.nth_root_reverse(Fraction(1, 4), 2, 32, family)
    assert fraction == root == Fraction(integer, radix)
    for marked_seed in ("1/2", "root(2,1/4)"):
        assert (
            main(
                [
                    family.value,
                    "--seed",
                    marked_seed,
                    "--nth",
                    "32",
                    "--format",
                    "json",
                ],
                shared_cache=False,
            )
            == 0
        )
        assert json.loads(capsys.readouterr().out)["value"] == str(fraction)
    assert len(calls) == 5 and all(cells == calls[0] for cells in calls)


def test_source_refuses_invalid_and_zero_is_explicit() -> None:
    assert admit_finite_radix_source(0, 6, 2, 8, 32).cells is None
    for value in (-1, True):
        with pytest.raises((TypeError, ValueError)):
            admit_finite_radix_source(value, 6, 2, 8, 32)
    with pytest.raises(ValueError, match="active scratch reservation"):
        admit_finite_radix_source(1, 6, 2, 8, 256)


@pytest.mark.parametrize("radix,multiplier", [(6, 2), (6, 3), (14, 2)])
def test_wide_source_uses_live_reservation_and_same_canonical_chart(
    radix: int, multiplier: int
) -> None:
    from number_compiler.resources.ledger import ResourceLedger
    from number_compiler.sequences.even_reverse.wide_h_scratch import WIDE_SCRATCH_NODES

    ledger = ResourceLedger(max_nodes=WIDE_SCRATCH_NODES)
    owner = ledger.register("wide-finite-source-test", "finite_chart_scratch")
    ledger.reserve(owner, nodes=WIDE_SCRATCH_NODES)
    try:
        for seed in (1, radix**64 + 2, radix**100 + radix**8):
            result = admit_finite_radix_source(
                seed,
                radix,
                multiplier,
                4096,
                256,
                scratch_ledger=ledger,
                scratch_owner=owner,
            )
            assert result.cells is not None
            value = sum(
                cell * (radix * radix) ** i for i, cell in enumerate(result.cells)
            )
            assert result.first == core.bounded_step(seed, radix, multiplier, 4096)
            assert value * multiplier == result.first
    finally:
        ledger.release(owner, nodes=WIDE_SCRATCH_NODES)
    assert ledger.nodes == 0


@pytest.mark.parametrize("radix,multiplier", [(6, 2), (6, 3), (14, 2)])
def test_wide_packer_at_511_512_513_digits(radix: int, multiplier: int) -> None:
    from number_compiler.resources.ledger import ResourceLedger
    from number_compiler.sequences.even_reverse.wide_h_scratch import WIDE_SCRATCH_NODES

    ledger = ResourceLedger(max_nodes=WIDE_SCRATCH_NODES)
    owner = ledger.register("wide-packer-boundary", "finite_chart_scratch")
    ledger.reserve(owner, nodes=WIDE_SCRATCH_NODES)
    try:
        for width in (511, 512, 513):
            seed = radix ** (width - 1) + 2
            result = admit_finite_radix_source(
                seed,
                radix,
                multiplier,
                4096,
                256,
                scratch_ledger=ledger,
                scratch_owner=owner,
            )
            assert result.first == core.bounded_step(seed, radix, multiplier, 4096)
            if width <= 512:
                assert (
                    result.cells is not None and len(result.cells) == (width + 1) // 2
                )
                value = sum(
                    cell * (radix * radix) ** i for i, cell in enumerate(result.cells)
                )
                assert multiplier * value == result.first
            else:
                assert result.cells is None
    finally:
        ledger.release(owner, nodes=WIDE_SCRATCH_NODES)
    assert ledger.nodes == 0
