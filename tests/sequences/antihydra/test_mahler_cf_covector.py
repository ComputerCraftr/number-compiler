"""Physical chronology, polynomial coefficients and one-sided CF exclusion."""

from fractions import Fraction
from math import comb
from random import Random
from unittest.mock import patch

import pytest

from number_compiler.arithmetic.automata.pointed_cauchy import CauchyPlan
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields.covector_power import cyclic_pullback
from number_compiler.arithmetic.fields.ordered_matrix import (
    Matrix2,
    homogeneous_pullback,
)
from number_compiler.resources.ledger import LedgerReservation, ResourceLedger
from number_compiler.sequences.antihydra.mahler_cf_covector import (
    complete_character,
    settled_covector,
)
from number_compiler.sequences.antihydra.mahler_cf_dyadic_inlet import SettledPow5Inlet
from number_compiler.sequences.antihydra.mahler_cf_exclusion import (
    exclude_cf_polynomial,
)
from number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks import (
    Pow5OrderedBlockSource,
)
from number_compiler.sequences.antihydra.mahler_pow5_source import Pow5CFSource
from tests.support.pow5_temporal_oracle import literal_temporal_band

Form = tuple[int, ...]
_D = (0, -1, 0, 0, 0, 1, 0)


def _expand(form: Form, matrix: Matrix2) -> Form:
    a, b, c, d = matrix.entries
    r = matrix.modulus
    v = [0] * len(form)
    for i, term in enumerate(form):
        h = len(form) - 1 - i
        for x in range(i + 1):
            for y in range(h + 1):
                v[x + y] += (
                    term
                    * comb(i, x)
                    * comb(h, y)
                    * a**x
                    * b ** (i - x)
                    * c**y
                    * d ** (h - y)
                )
    return tuple(t if r is None else t % r for t in v)


def _times(f: Form, g: Form) -> Form:
    values = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            values[i + j] += x * y
    return tuple(values)


@pytest.mark.parametrize("ring", [None, 2, 8, 25, 625])
def test_horner_is_an_integer_polynomial_identity(ring: int | None) -> None:
    rng = Random(826)
    for _ in range(40):
        form = tuple(rng.randrange(-256, 257) for _ in range(rng.randrange(1, 16)))
        for m in ((2, 0, 0, -3), (0, 7, -5, 0), (0, 0, 0, 0), (5, 1, 3, -2)):
            matrix = Matrix2(m, ring)
            assert homogeneous_pullback(form, matrix) == _expand(form, matrix)


@pytest.mark.parametrize("grade", range(1, 9))
def test_order_and_lift_including_repeated_eigenvalues(grade: int) -> None:
    rng = Random(821 + grade)
    ring = 5**grade
    routes: set[str] = set()
    for entries in (
        (19, 3, 6, 1),
        (1, 1, 0, 1),
        (0, 1, 2, 0),
        (3, 0, 0, 3),
        (6, 5, 10, 11),
    ):
        matrix = Matrix2(entries, ring)
        for n in (0, 3, 8, 16, (1 << 4010) + 17):
            form = (1, 5, 2, 5 ** (grade - 1), rng.randrange(10), 12)
            result = cyclic_pullback(matrix, form, n)
            routes.add(result.route)
            assert result.differences < grade
            assert result.coefficients == _expand(form, matrix.power(n))
            original = tuple(t % ring for t in form)
            assert _expand(form, matrix.power(result.order)) == original
            for p in (2, 3, 5):
                if result.order % p == 0:
                    assert _expand(form, matrix.power(result.order // p)) != original
    assert {"split", "principal"} <= routes


def test_stationary_invariant_before_powers_and_noninvariant_budget() -> None:
    ledger = ResourceLedger()
    form: Form = (1,)
    with patch.object(Matrix2, "power", side_effect=AssertionError("opened power")):
        for _ in range(32):
            form = _times(form, (-1, -6, 2))
            answer = settled_covector(
                2, 2, 2, 10**100, form, None, ledger=ledger, max_observer_terms=0
            )
            assert answer.route == "quadratic-invariant" and answer.coefficients == form
        with pytest.raises(BlockContextBudgetExceeded):
            settled_covector(2, 2, 2, 10**100, (*form[:-1], 0), None, ledger=ledger)
    assert ledger.nodes == ledger.entries == 0


def test_actual_chronology_constant_bands_and_cycle_tails() -> None:
    rng = Random(6141)
    ledger = ResourceLedger()
    for _ in range(270):
        cut = rng.randrange(1, 10)
        width = rng.randint(1, cut)
        start = rng.randrange(cut, cut + 33)
        n = rng.randrange(0, 345)
        ring = 5 ** rng.randint(1, 8)
        form = tuple(rng.randrange(-65, 66) * rng.choice((1, 5, 25)) for _ in range(7))
        left, right = literal_temporal_band(start, cut, width, n, ring)
        expected = _expand(form, Matrix2((*left, *right), ring))
        actual = settled_covector(start, cut, width, n, form, ring, ledger=ledger)
        assert actual.coefficients == expected
        assert actual.opened_digits == width * actual.opened_rows
        if cut <= 2:
            assert actual.opened_rows == 0
    assert ledger.nodes == ledger.entries == 0


def test_production_inlets_recheck_ownership_and_charge() -> None:
    ledger = ResourceLedger()
    args = (8, 6, 100005, (1, 3, 2), 25)
    with Pow5OrderedBlockSource(ledger, reciprocal=True) as source:
        source.row_digits(7, max_bits=100)
        block = source.next_block(1, 100, prefix_limit=1)
        usage = (ledger.nodes, ledger.entries)
        result = block.temporal_covector(*args, max_observer_terms=192)
        assert result.opened_digits == 192
        with pytest.raises(BlockContextBudgetExceeded):
            block.temporal_covector(*args, max_observer_terms=191)
        assert usage == (ledger.nodes, ledger.entries)
        source.next_block(1, 100, prefix_limit=1)
        with pytest.raises((RuntimeError, ValueError)):
            block.temporal_covector(*args)
    inlet = SettledPow5Inlet(8, 8)
    with LedgerReservation(
        ledger, ledger.register("cf-test", "observer-scratch")
    ) as scratch:
        assert result == inlet.temporal_covector(6, 100005, (1, 3, 2), 25, scratch)
        object.__setattr__(inlet, "unit", 3)
        with pytest.raises(ValueError):
            inlet.temporal_covector(6, 100005, (1, 3, 2), 25, scratch)
    assert ledger.nodes == ledger.entries == 0


def test_unpadded_character_including_nonzero_projective_values() -> None:
    ledger = ResourceLedger()
    # (X^25 Y - X Y^25)/(X^5 Y-X Y^5) takes value one at (1,0).
    invariant = tuple(int(i % 4 == 0) for i in range(21))
    with Pow5CFSource(ledger) as owner:
        owner.next_row()
        with patch.object(
            Pow5CFSource, "next_row", side_effect=AssertionError("opened row")
        ):
            answer = owner.complete_covector(1 << 4000, invariant, 5)
            assert answer.coefficients == invariant and answer.opened_digits == 0
            sign = owner.complete_covector(10**200, _D, 5)
            left = complete_character(2, 10**100, _D, 5, ledger=ledger)
            right = complete_character(
                2 + 10**100, 10**200 - 10**100, left.coefficients, 5, ledger=ledger
            )
            assert right == sign
            with pytest.raises(ValueError):
                owner.complete_covector(100, _D, 25)
    with pytest.raises(RuntimeError):
        owner.complete_covector(2, _D, 5)
    for start in range(1, 10):
        for n in (0, 1, 7, 20, 53):
            m = Matrix2.identity(25)
            for e in range(start, start + n):
                for digit in str(5**e):
                    m = m.multiply(Matrix2.digit(1 + int(digit), 25))
            form = tuple(5 * t for t in _D)
            assert complete_character(
                start, n, form, 25, ledger=ledger
            ).coefficients == _expand(form, m)
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("prime", [2, 3, 5])
@pytest.mark.parametrize("units", [False, True])
def test_tapered_difference_width_for_broad_cauchy(prime: int, units: bool) -> None:
    charges: list[int] = []
    plan = CauchyPlan.issue(0, 4096, prime, 8, charges.append, unit_nodes=units)
    assert len(plan.nodes) <= (8 if units else 8 * prime)
    powers = (0, 1, 7, 31, 126, 512, 4095, 4096)
    answer = plan.recover(
        lambda x, m: tuple(pow(x, t, m) for t in powers), charges.append
    )
    assert answer == (1,) * len(powers) and sum(charges) > 0


def test_nonperiodicity_guard_and_true_root_survival() -> None:
    ledger = ResourceLedger()
    with patch.object(
        Pow5OrderedBlockSource,
        "next_block",
        side_effect=AssertionError("opened source"),
    ):
        for poly in ((-1, 6), (-3, 19, 1)):
            cert = exclude_cf_polynomial(poly, ledger=ledger, max_coefficients=0)
            assert (
                cert.excluded and cert.first_prefix is None and not cert.source_blocks
            )
    # 3/19 is strictly inside (1/7,1/6), then becomes an endpoint.
    repeated = _times(_times((-3, 19), (-3, 19)), (2, 1))
    result = exclude_cf_polynomial(repeated, ledger=ledger, max_coefficients=1)
    assert not result.excluded and result.remaining_roots == 1
    result = exclude_cf_polynomial(repeated, ledger=ledger, max_coefficients=1000)
    assert result.first_prefix == 2 and result.previous_roots == 1
    assert result.action == (19, 6, 3, 1) and result.remaining_roots == 0
    assert ledger.nodes == ledger.entries == 0


def test_real_root_first_hit_versus_independent_literal_cylinders() -> None:
    ledger = ResourceLedger()
    rng = Random(751)
    m = Matrix2.identity()
    windows = [(Fraction(0), Fraction(1))]
    for e in range(1, 30):
        for digit in str(5**e):
            m = m.multiply(Matrix2.digit(int(digit) + 1))
            q, r, p, s = m.entries
            bounds = sorted((Fraction(p, q), Fraction(p + s, q + r)))
            windows.append((bounds[0], bounds[1]))
    for _ in range(48):
        positions = [rng.randrange(1, 150) for _ in range(4)]
        f: Form = (1,)
        roots: set[Fraction] = set()
        for j in positions:
            v = windows[j][rng.randrange(2)]
            roots.add(v)
            f = _times(f, (-v.numerator, v.denominator))
        f = _times(f, (1, 0, 1))
        first = next(
            j for j, (a, b) in enumerate(windows) if not any(a < x < b for x in roots)
        )
        actual = exclude_cf_polynomial(f, ledger=ledger, locate_first=True)
        assert actual.first_prefix == first and actual.remaining_roots == 0
    assert ledger.nodes == ledger.entries == 0


def test_derivative_quotient_and_central_sign_before_acquisition() -> None:
    ledger = ResourceLedger()
    form = (0,) * 25 + (1,)
    order = 60 * (1 << 15)
    with patch(
        "number_compiler.sequences.antihydra.mahler_cf_temporal_band.fold_temporal_rows",
        side_effect=AssertionError("cold acquisition"),
    ):
        reduced = settled_covector(
            18, 18, 17, order, form, 125, ledger=ledger, max_observer_terms=0
        )
        assert reduced.coefficients == form and reduced.matrix_modulus == 5
        even = settled_covector(
            18, 18, 18, order // 2, (1, 3, 2), 5, ledger=ledger, max_observer_terms=0
        )
        assert even.coefficients == (1, 3, 2)
    for n, ring in ((25, 125), (5, 25), (2, 25), (10, 125)):
        f = (0,) * n + (1,)
        limit = 30 * 32 if n % 2 == 0 else 60 * 32
        left, right = literal_temporal_band(10, 8, 6, limit - 3, ring)
        expected = _expand(f, Matrix2((*left, *right), ring))
        result = settled_covector(10, 8, 6, limit - 3, f, ring, ledger=ledger)
        assert result.coefficients == expected
        if n in (25, 5):
            assert result.route == "inverse-remainder" and result.opened_rows == 3
    assert ledger.nodes == ledger.entries == 0


def test_one_digit_exact_sign_before_powering() -> None:
    ledger = ResourceLedger()
    for cut, a in ((1, 6), (2, 3)):
        q = (-1, -a, 1)
        assert _expand(q, Matrix2.digit(a)) == tuple(-x for x in q)
        with patch.object(Matrix2, "power", side_effect=AssertionError("opened power")):
            for copies in (1, 2, 3, 16):
                f: Form = (1,)
                for _ in range(copies):
                    f = _times(f, q)
                for rows in (1 << 4095, (1 << 4095) + 1):
                    result = settled_covector(cut, cut, 1, rows, f, None, ledger=ledger)
                    assert result.coefficients == tuple(
                        (-1) ** (copies * rows % 2) * x for x in f
                    )
                    assert result.cycle_order == 1 + copies % 2
    assert ledger.nodes == ledger.entries == 0
