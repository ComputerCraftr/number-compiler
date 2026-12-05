"""Source authority and exact arithmetic for the NC19 carry projections."""

from __future__ import annotations

from collections.abc import Callable, Generator
from contextlib import contextmanager
from fractions import Fraction
from typing import NoReturn

import pytest

from number_compiler.arithmetic.contracts.block_effect import (
    BlockContextBudgetExceeded,
)
from number_compiler.arithmetic.fields.skew_transfer import SkewTransfer
from number_compiler.hashlife.execution.dyadic_return_actions import append_source
from number_compiler.hashlife.execution.dyadic_return_records import (
    DyadicReturnSourceRecord,
)
from number_compiler.hashlife.execution.dyadic_return_runs import (
    RunArithmeticWorkspace,
)
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.antihydra import (
    mahler_diagonal_carry,
)
from number_compiler.sequences.antihydra import (
    mahler_x15_source_morphism as x15_module,
)
from number_compiler.sequences.antihydra.arithmetic_images import (
    AntihydraArithmeticImageWorkspace,
)
from number_compiler.sequences.antihydra.mahler_carry_quotient import (
    IssuedWeightedCarry,
    WeightedCarryClass,
    issued_weighted_carry,
    project_weighted_carry,
)
from number_compiler.sequences.antihydra.mahler_x15_source_morphism import (
    X15CarryMorphism,
    X15LaurentCarryInProjection,
    two_parent_x15_floor,
)
from number_compiler.sequences.antihydra.runtime import AntihydraArithmeticTerm
from tests.support.private_attributes import private_test_attribute


def _literal(ticks: int) -> tuple[int, int, int, int]:
    centered = 7
    delta = minimum = odd_h_steps = 0
    for _ in range(ticks):
        bit = centered & 1
        delta += 3 * bit - 1
        minimum = min(minimum, delta)
        odd_h_steps += 1 - bit
        centered = (3 * centered + bit) >> 1
    return centered, delta, minimum, odd_h_steps


def _centered_word(source: int, ticks: int) -> tuple[int, ...]:
    bits: list[int] = []
    centered = source
    for _ in range(ticks):
        bit = centered & 1
        bits.append(bit)
        centered = (3 * centered + bit) >> 1
    return tuple(bits)


def _digits(value: int, width: int) -> list[int]:
    result: list[int] = []
    for _ in range(width):
        value, digit = divmod(value, 10)
        result.append(digit)
    return result


def _carry_tape(digits: list[int], multiplier: int) -> list[int]:
    """Independent decimal long-multiplication reference."""
    carries: list[int] = []
    carry = 0
    for digit in digits[:-1]:
        carry, _remainder = divmod(multiplier * digit + carry, 10)
        carries.append(carry)
    return carries


@contextmanager
def _issued(
    ticks: int,
) -> Generator[
    tuple[
        AntihydraArithmeticImageWorkspace,
        IssuedWeightedCarry,
        RunArithmeticWorkspace,
    ]
]:
    ledger = ResourceLedger()
    workspace = AntihydraArithmeticImageWorkspace(ledger, ticks, shared_cache=False)
    scratch = RunArithmeticWorkspace.for_ledger(ledger, "nc19-weighted-carry-test")
    try:
        with scratch.scope():
            carry = project_weighted_carry(workspace, reserve_bits=scratch.require_bits)
            yield workspace, carry, scratch
    finally:
        workspace.dispose()


@pytest.mark.parametrize("ticks", (0, 1, 6, 64, 128))
def test_weighted_carry_matches_literal_centered_and_physical_orbits(
    ticks: int,
) -> None:
    with _issued(ticks) as (workspace, carry, _scratch):
        endpoint, delta, minimum, odd_h_steps = _literal(ticks)
        assert (
            carry.endpoint(7),
            carry.delta,
            carry.minimum,
            carry.odd_h_steps,
        ) == (endpoint, delta, minimum, odd_h_steps)
        assert carry.innovation == (endpoint << ticks) - 3**ticks * 7
        physical = carry.physical_transfer
        assert physical.offset == (carry.innovation + carry.denominator - carry.gain)
        numerator = physical.upper * 8 + physical.offset
        assert not numerator & (physical.lower - 1)
        assert numerator >> ticks == workspace.endpoint() == endpoint + 1


def test_issued_weighted_carry_projects_physical_prefixes_without_replay(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    ticks = 3072
    positions = (0, 1, 2, 511, 1536, 2049, ticks - 1, ticks)
    with _issued(ticks) as (_workspace, carry, scratch):

        def no_new_action(*_args: object, **_kwargs: object) -> NoReturn:
            pytest.fail("a physical prefix projection requested a new action")

        monkeypatch.setattr(
            AntihydraArithmeticImageWorkspace, "action_for_extent", no_new_action
        )
        for position in positions:
            assert (
                carry.centered_state_at(position, reserve_bits=scratch.require_bits)
                == _literal(position)[0]
            )
        for position in (-1, ticks + 1, True):
            with pytest.raises(ValueError, match="outside the issued carry extent"):
                carry.centered_state_at(position, reserve_bits=scratch.require_bits)


def test_physical_prefix_does_not_require_a_strict_half_tail() -> None:
    term = AntihydraArithmeticTerm(64, shared_cache=False)
    assert term.value() == _literal(64)[0] + 1
    # Physical A=7 has two initial odd steps, which require U >= 5/9.
    assert term.physical_value_at(2) == 18
    for position in (0, 2, 31, 64):
        assert term.physical_value_at(position) == _literal(position)[0] + 1


@pytest.mark.parametrize("ticks", (0, 1, 6, 64, 128))
@pytest.mark.parametrize("places", (1, 2, 4))
def test_laurent_carry_projection_joins_at_the_issued_physical_endpoint(
    ticks: int, places: int
) -> None:
    with _issued(ticks) as (workspace, carry, scratch):
        endpoint = workspace.endpoint()
        projection = carry.next_laurent_carry_projection(
            places, reserve_bits=scratch.require_bits
        )
        modulus = 10**places
        lower = endpoint % modulus
        expected_upper, expected_remainder = divmod(
            15 * lower - 5 * (lower & 1), modulus
        )
        assert type(projection) is X15LaurentCarryInProjection
        assert projection.target == endpoint
        assert projection.lower_residue == lower
        assert projection.parity == endpoint & 1
        assert (projection.upper_carry, projection.remainder) == (
            expected_upper,
            expected_remainder,
        )
        assert projection.places == places
        assert projection.modulus == modulus


@pytest.mark.parametrize("ticks", (0, 1, 2, 6, 31, 64, 127))
def test_issued_weighted_parent_lifts_both_exact_dyadic_children(ticks: int) -> None:
    with _issued(ticks) as (_workspace, carry, scratch):
        parent = WeightedCarryClass.from_issued(carry)
        parent_word = _centered_word(parent.residue, ticks)
        assert parent.first_centered_bit == (
            None if not parent_word else parent_word[0]
        )
        assert parent.last_centered_bit == (
            None if not parent_word else parent_word[-1]
        )
        children = carry.demanded_weighted_next_depth_classes(
            reserve_bits=scratch.require_bits
        )
        assert children == parent.lift_children()
        centered = carry.centered_source
        assert children[(centered >> ticks) & 1].endpoint(centered) == (
            (3 * (carry.endpoint(centered) + 1) - ((carry.endpoint(centered) + 1) & 1))
            // 2
            - 1
        )
        for source, child in (
            (parent.residue, children[0]),
            (parent.residue + (1 << ticks), children[1]),
        ):
            child_word = _centered_word(source, ticks + 1)
            assert child.first_centered_bit == child_word[0]
            assert child.last_centered_bit == child_word[-1]
            before = parent.endpoint(source) + 1
            after = child.endpoint(source) + 1
            assert after == (3 * before - (before & 1)) // 2
            assert child.correction == 3 * parent.correction + (1 << ticks) * (
                before & 1
            )
            assert child.delta == parent.delta + 3 * (parent.endpoint(source) & 1) - 1
            assert child.minimum == min(parent.minimum, child.delta)


def test_issued_next_decimal_projection_does_not_build_a_second_x15_action(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    with _issued(31) as (_workspace, carry, scratch):

        def forbidden(*_args: object, **_kwargs: object) -> NoReturn:
            raise AssertionError("next physical carry rebuilt an x15 morphism")

        monkeypatch.setattr(X15CarryMorphism, "from_carry", forbidden)
        projection = carry.next_laurent_carry_projection(
            5, reserve_bits=scratch.require_bits
        )
        endpoint = carry.endpoint(carry.centered_source) + 1
        next_endpoint = (3 * endpoint - (endpoint & 1)) // 2
        assert projection.target == endpoint
        assert projection.lower_residue == endpoint % (10**5)
        assert projection.next_endpoint_parity == next_endpoint & 1


@pytest.mark.parametrize("ticks", (0, 1, 7, 31))
def test_issued_x15_borrow_frontier_matches_physical_binary_chunks(ticks: int) -> None:
    with _issued(ticks) as (_workspace, carry, scratch):
        morphism = X15CarryMorphism.from_carry(carry, reserve_bits=scratch.require_bits)
        positions = (ticks, 0, 5, ticks)
        frontier = morphism.dyadic_borrow_frontier(
            positions,
            chunk_width=6,
            reserve_bits=scratch.require_bits,
        )
        raw = 15**ticks * morphism.integer_source
        correction = 5**ticks * morphism.floor_correction
        physical = 10**ticks * morphism.integer_endpoint
        assert raw - correction == physical
        assert tuple(cut.position for cut in frontier.cuts) == positions
        for cut in frontier.cuts:
            chunk_mask = (1 << cut.width) - 1
            lower_mask = (1 << cut.position) - 1
            upper_mask = (1 << (cut.position + cut.width)) - 1
            assert cut.borrow_in == int(
                raw % (lower_mask + 1) < correction % (lower_mask + 1)
            )
            assert cut.borrow_out == int(
                raw % (upper_mask + 1) < correction % (upper_mask + 1)
            )
            assert cut.raw_chunk == (raw >> cut.position) & chunk_mask
            assert cut.correction_chunk == (correction >> cut.position) & chunk_mask
            assert cut.physical_chunk == (physical >> cut.position) & chunk_mask


def test_x15_binary_cut_keeps_source_and_signed_borrow_boundaries() -> None:
    # At tick four the source is 8 and its physical endpoint is 40.
    # The raw and correction residues agree below bit 7 and differ at bit 8.
    with _issued(4) as (_workspace, carry, scratch):
        morphism = carry.x15_morphism(reserve_bits=scratch.require_bits)
        frontier = morphism.dyadic_borrow_frontier(
            (7, 8), chunk_width=3, reserve_bits=scratch.require_bits
        )
        raw = 15**4 * 8
        correction = 5**4 * 8
        assert morphism.integer_source == 8
        assert morphism.integer_endpoint == 40
        assert morphism.floor_correction == 8
        assert raw - correction == 10**4 * 40
        assert tuple(cut.borrow_in for cut in frontier.cuts) == (0, 1)
        assert frontier.cuts[1].borrow_out == 0
        assert frontier.cuts[1].physical_chunk == ((raw - correction) >> 8) & 7

        object.__setattr__(morphism, "floor_correction", morphism.floor_correction + 1)
        reservations: list[int] = []
        with pytest.raises(ValueError, match="source owner"):
            morphism.dyadic_borrow_frontier(
                (8,), chunk_width=3, reserve_bits=reservations.append
            )
        assert not reservations


def test_x15_zero_binary_prefix_reuses_source_product(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    with _issued(64) as (_workspace, carry, scratch):
        morphism = carry.x15_morphism(reserve_bits=scratch.require_bits)
        positions = (0, 19, 57, 19)

        def no_second_product(*_args: object, **_kwargs: object) -> NoReturn:
            raise AssertionError(
                "the physical zero prefix already determines the borrow"
            )

        monkeypatch.setattr(
            x15_module, "compute_dyadic_borrow_frontier", no_second_product
        )
        frontier = morphism.dyadic_borrow_frontier(
            positions, chunk_width=7, reserve_bits=scratch.require_bits
        )
        assert frontier.cuts[1] is frontier.cuts[3]
        raw = 15**64 * 8
        correction = 5**64 * morphism.floor_correction
        for cut in frontier.cuts:
            mask = (1 << cut.width) - 1
            assert cut.raw_chunk == (raw >> cut.position) & mask
            assert cut.correction_chunk == (correction >> cut.position) & mask
            assert cut.physical_chunk == cut.borrow_in == cut.borrow_out == 0

        def refuse(_bits: int) -> NoReturn:
            raise BlockContextBudgetExceeded("refused source span")

        with pytest.raises(BlockContextBudgetExceeded, match="refused source span"):
            morphism.dyadic_borrow_frontier(
                positions, chunk_width=7, reserve_bits=refuse
            )


def test_laurent_carry_projection_is_snapshot_and_rejects_mutated_action() -> None:
    with _issued(8) as (_workspace, carry, scratch):
        projection = carry.next_laurent_carry_projection(
            3, reserve_bits=scratch.require_bits
        )
        original_target = projection.target
        object.__setattr__(carry, "innovation", carry.innovation + 1)
        assert projection.target == original_target
        reserved: list[int] = []
        with pytest.raises(ValueError, match="source owner"):
            carry.next_laurent_carry_projection(3, reserve_bits=reserved.append)
        assert not reserved


def test_cold_producer_uses_authenticated_origin_and_request_local_blocks() -> None:
    ledger = ResourceLedger()
    workspace = AntihydraArithmeticImageWorkspace(ledger, 128, shared_cache=False)
    scratch = RunArithmeticWorkspace.for_ledger(ledger, "nc19-cold-producer-test")
    try:
        origin = workspace.scheduler.source_image_origin(
            workspace, workspace.root_source
        )
        source = workspace.scheduler.source_image_view(workspace, origin)
        with scratch.scope():
            carry = issued_weighted_carry(
                workspace,
                source,
                workspace.root_action,
                reserve_bits=scratch.require_bits,
            )
            assert carry.endpoint(7) == workspace.endpoint() - 1
            assert carry.cap_hat is None
        counters = ledger.counters
        requests = counters["antihydra_arithmetic_weighted_carry_requests"]
        block_requests = counters["antihydra_arithmetic_weighted_carry_block_requests"]
        block_hits = counters["antihydra_arithmetic_weighted_carry_block_hits"]
        block_misses = counters["antihydra_arithmetic_weighted_carry_block_misses"]
        leaf_steps = counters["antihydra_arithmetic_weighted_carry_leaf_steps"]
        assert requests >= 1
        assert block_requests > 0
        assert block_hits + block_misses == block_requests
        assert 0 < leaf_steps <= requests * 128
        assert counters["antihydra_arithmetic_weighted_carry_operand_bits"] > 0
    finally:
        workspace.dispose()


def test_failed_cold_producer_publishes_shared_scheduler_work(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    ledger = ResourceLedger()
    workspace = AntihydraArithmeticImageWorkspace(ledger, 128, shared_cache=False)
    scratch = RunArithmeticWorkspace.for_ledger(ledger, "nc19-cold-failure-test")
    try:
        origin = workspace.scheduler.source_image_origin(
            workspace, workspace.root_source
        )
        source = workspace.scheduler.source_image_view(workspace, origin)
        counters_before = ledger.counters
        requests_before = counters_before.get(
            "antihydra_arithmetic_weighted_carry_block_requests", 0
        )
        misses_before = counters_before.get(
            "antihydra_arithmetic_weighted_carry_block_misses", 0
        )
        steps_before = counters_before.get(
            "antihydra_arithmetic_weighted_carry_leaf_steps", 0
        )

        def fail_after_shared_work(
            owner: AntihydraArithmeticImageWorkspace,
            _width: int,
            _residue: int,
            *,
            retain_cache: bool,
        ) -> None:
            assert not retain_cache
            owner.ledger.bump(f"{owner.counter_prefix}_finite_block_lookups", 2)
            owner.ledger.bump(f"{owner.counter_prefix}_finite_block_misses", 2)
            owner.ledger.bump(f"{owner.counter_prefix}_transient_leaf_steps", 3)
            raise RuntimeError("injected weighted carry construction failure")

        monkeypatch.setattr(
            "number_compiler.sequences.antihydra.mahler_carry_quotient."
            "balanced_residue_effect",
            fail_after_shared_work,
        )
        with scratch.scope(), pytest.raises(RuntimeError, match="injected weighted"):
            issued_weighted_carry(
                workspace,
                source,
                workspace.root_action,
                reserve_bits=scratch.require_bits,
            )
        counters = ledger.counters
        assert (
            counters["antihydra_arithmetic_weighted_carry_block_requests"]
            - requests_before
            == 2
        )
        assert (
            counters["antihydra_arithmetic_weighted_carry_block_misses"] - misses_before
            == 2
        )
        assert (
            counters["antihydra_arithmetic_weighted_carry_leaf_steps"] - steps_before
            == 3
        )
    finally:
        workspace.dispose()


def test_x15_morphism_keeps_raw_floor_and_physical_iteration_distinct() -> None:
    with _issued(6) as (_workspace, carry, scratch):
        morphism = carry.x15_morphism(reserve_bits=scratch.require_bits)
        cut = morphism.coupled_integer_cut()
        endpoint, _delta, _minimum, _odd = _literal(6)
        raw_quotient, raw_remainder = divmod(3**6 * 8, 2**6)
        assert (cut.raw_quotient, cut.raw_remainder) == (
            raw_quotient,
            raw_remainder,
        )
        assert cut.physical_endpoint == endpoint + 1
        assert cut.raw_quotient > cut.physical_endpoint
        assert cut.floor_correction == (
            raw_remainder + cut.denominator * (raw_quotient - cut.physical_endpoint)
        )
        scaled = morphism.scaled_integer_pair(reserve_bits=scratch.require_bits)
        assert scaled.raw_numerator - scaled.floor_numerator == (
            scaled.physical_numerator
        )


def test_issued_x15_morphism_reuses_authenticated_tripling_gain(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    with _issued(32) as (_workspace, carry, scratch):
        issued_gain = carry.gain
        issued_skew = carry.skew
        width = carry.width

        def forbid_duplicate_gain(*args: object, **kwargs: object) -> NoReturn:
            if args == (3, width) and not kwargs:
                raise AssertionError("X15 issuer recomputed the issued 3^width gain")
            raise AssertionError("unexpected exponentiation during X15 issuance")

        monkeypatch.setattr(x15_module, "pow", forbid_duplicate_gain, raising=False)
        morphism = carry.x15_morphism(reserve_bits=scratch.require_bits)
        assert morphism.gain == issued_gain
        assert morphism.centered_skew == issued_skew


def test_two_parent_x15_recurrence_checks_both_polynomial_forms() -> None:
    result = two_parent_x15_floor(7, 108, 3, 4)
    assert result.future == 1624
    assert result.remainder_correction == 3
    with pytest.raises(ArithmeticError, match="different sources"):
        two_parent_x15_floor(7, 109, 3, 4)


def test_composed_x15_validation_does_not_recompose_coefficients(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    ledger = ResourceLedger()
    workspace = AntihydraArithmeticImageWorkspace(ledger, 1, shared_cache=False)
    scratch = RunArithmeticWorkspace.for_ledger(ledger, "nc19-x15-join-test")
    try:
        first_origin = workspace.scheduler.source_image_origin(
            workspace, workspace.root_source
        )
        first_source = workspace.scheduler.source_image_view(workspace, first_origin)
        second_id = append_source(
            workspace,
            DyadicReturnSourceRecord(0, 1, 6, None, None, None, 0, True),
        )
        second_origin = workspace.scheduler.source_image_origin(workspace, second_id)
        second_source = workspace.scheduler.source_image_view(workspace, second_origin)
        with scratch.scope():
            first = issued_weighted_carry(
                workspace,
                first_source,
                workspace.root_action,
                reserve_bits=scratch.require_bits,
            ).x15_morphism(reserve_bits=scratch.require_bits)
            second = issued_weighted_carry(
                workspace,
                second_source,
                workspace.root_action,
                reserve_bits=scratch.require_bits,
            ).x15_morphism(reserve_bits=scratch.require_bits)
            joined = first.then(second, reserve_bits=scratch.require_bits)

            def forbidden(*_args: object, **_kwargs: object) -> None:
                raise AssertionError("completed x15 validation recomposed coefficients")

            monkeypatch.setattr(SkewTransfer, "then", forbidden)
            joined.require_issued()
            assert joined.endpoint == second.endpoint
    finally:
        workspace.dispose()


def test_recomputed_self_snapshot_cannot_forge_x15_issuance() -> None:
    with _issued(1) as (_workspace, carry, scratch):
        genuine = carry.x15_morphism(reserve_bits=scratch.require_bits)
        forged = object.__new__(X15CarryMorphism)
        for name in (
            "source",
            "ticks",
            "gain",
            "denominator",
            "endpoint",
            "floor_correction",
            "_carry",
            "_parents",
            "_owner",
            "_issuer",
            "_certificate",
        ):
            object.__setattr__(forged, name, getattr(genuine, name))
        object.__setattr__(forged, "innovation", genuine.innovation + 2)
        object.__setattr__(
            forged,
            "centered_skew",
            SkewTransfer(genuine.gain, genuine.innovation + 2, genuine.denominator),
        )
        object.__setattr__(forged, "_snapshot", forged.publication_payload())
        with pytest.raises(ValueError, match="not issued"):
            forged.require_issued()


def test_diagonal_field_uses_same_raw_and_physical_source_seam() -> None:
    with _issued(3) as (_workspace, carry, scratch):
        morphism = carry.x15_morphism(reserve_bits=scratch.require_bits)
        field = morphism.diagonal_tower().packed_field(
            12,
            max_columns=32,
            max_observer_terms=32,
            reserve_bits=scratch.require_bits,
            moduli=(99, 101),
        )
        assert field.source_h == 8
        assert field.endpoint_h == 27
        assert field.spatial_columns == 12
        assert field.vectors.columns == 12
        assert field.vectors.lane_value(3, "physical_floor_digit_correction") == 5
        assert (
            sum(
                field.vectors.lane_value(index, "physical_floor_digit_correction")
                for index in range(12)
            )
            == 5
        )
        assert tuple(item.modulus for item in field.projection_moduli) == (99, 101)
        assert field.temporal_intermediate_rows == 0


@pytest.mark.parametrize("ticks", (0, 1, 4, 12, 13, 32))
def test_diagonal_columns_match_independent_exact_power_fields(ticks: int) -> None:
    columns = ticks + 4
    with _issued(ticks) as (workspace, carry, scratch):
        field = (
            carry.x15_morphism(reserve_bits=scratch.require_bits)
            .diagonal_tower()
            .packed_field(
                columns,
                max_columns=64,
                max_observer_terms=64,
                reserve_bits=scratch.require_bits,
                moduli=(99, 100, 101, 1001),
            )
        )
        endpoint_h = _literal(ticks)[0] + 1
        raw_digits = _digits(15**ticks * 8, columns + 1)
        physical_digits = _digits(10**ticks * endpoint_h, columns + 1)
        next_physical_digits = _digits(
            10 ** (ticks + 1) * ((3 * endpoint_h) // 2), columns + 1
        )
        raw_carries = {
            multiplier: _carry_tape(raw_digits, multiplier)
            for multiplier in (14, 15, 210, 225)
        }
        physical_carries = {
            multiplier: _carry_tape(physical_digits, multiplier)
            for multiplier in (15, 210, 225)
        }
        vectors = field.vectors
        for index in range(columns):
            raw_digit = raw_digits[index]
            physical_digit = physical_digits[index]
            previous_cr15 = 0 if index == 0 else raw_carries[15][index - 1]
            previous_cp15 = 0 if index == 0 else physical_carries[15][index - 1]
            _raw_quotient, raw_next = divmod(15 * raw_digit + previous_cr15, 10)
            _physical_quotient, physical_unrounded = divmod(
                15 * physical_digit + previous_cp15, 10
            )
            local_floor = 5 * (endpoint_h & 1) if index == ticks else 0
            cr15 = raw_carries[15][index]
            cr14 = raw_carries[14][index]
            cr210 = raw_carries[210][index]
            cr225 = raw_carries[225][index]
            cp15 = physical_carries[15][index]
            cp210 = physical_carries[210][index]
            cp225 = physical_carries[225][index]
            raw_borrow = cr225 - cr210 - cr15
            physical_borrow = cp225 - cp210 - cp15
            raw_borrow_15 = cr15 - cr14
            expected = {
                "raw_digit": raw_digit,
                "physical_digit": physical_digit,
                "raw_next_digit": raw_next,
                "physical_next_digit": physical_unrounded - local_floor,
                "physical_floor_digit_correction": local_floor,
                "raw_carry_15": cr15,
                "physical_carry_15": cp15,
                "raw_borrow_225_15": raw_borrow,
                "physical_borrow_225_15": physical_borrow,
                "raw_borrow_15_1": raw_borrow_15,
                "raw_digit_decrease": int(
                    raw_digits[index + 1] > (15 * raw_digits[index + 1] + cr15) % 10
                ),
            }
            assert expected["physical_next_digit"] == next_physical_digits[index]
            assert {
                name: vectors.lane_value(index, name) for name in expected
            } == expected
        raw_225, raw_210, raw_15, raw_14 = (
            sum(cell * 10**i for i, cell in enumerate(raw_carries[m][:columns]))
            for m in (225, 210, 15, 14)
        )
        physical_225, physical_210, physical_15 = (
            sum(cell * 10**i for i, cell in enumerate(physical_carries[m][:columns]))
            for m in (225, 210, 15)
        )
        for projection in field.projection_moduli:
            modulus = projection.modulus
            assert (
                projection.raw_carry,
                projection.raw_borrow_225_15,
                projection.raw_borrow_15_1,
                projection.physical_carry,
                projection.physical_borrow_225_15,
            ) == tuple(
                value % modulus
                for value in (
                    raw_15,
                    raw_225 - raw_210 - raw_15,
                    raw_15 - raw_14,
                    physical_15,
                    physical_225 - physical_210 - physical_15,
                )
            )
        assert workspace.ledger.counters[
            "antihydra_arithmetic_diagonal_word_projections"
        ] == ((columns + 15) // 16) * len(field.projection_moduli)


def test_nonroot_h7_four_tick_cut_keeps_raw35_physical33_and_k39() -> None:
    ledger = ResourceLedger()
    workspace = AntihydraArithmeticImageWorkspace(ledger, 4, shared_cache=False)
    scratch = RunArithmeticWorkspace.for_ledger(ledger, "nc19-h7-cut-test")
    try:
        source_id = append_source(
            workspace,
            DyadicReturnSourceRecord(7, 4, 0, None, None, None, 0, True),
        )
        origin = workspace.scheduler.source_image_origin(workspace, source_id)
        source = workspace.scheduler.source_image_view(workspace, origin)
        with scratch.scope():
            carry = issued_weighted_carry(
                workspace,
                source,
                workspace.root_action,
                reserve_bits=scratch.require_bits,
            )
            morphism = carry.x15_morphism(reserve_bits=scratch.require_bits)
            cut = morphism.coupled_integer_cut()
            assert (cut.raw_quotient, cut.physical_endpoint) == (35, 33)
            assert cut.floor_correction == 39
            assert morphism.floor_correction == 39
    finally:
        workspace.dispose()


@pytest.mark.parametrize("ticks", (0, 1, 64))
def test_physical_diagonal_phase_cancels_issued_decimal_shift(
    ticks: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    with _issued(ticks) as (_workspace, carry, scratch):
        tower = carry.x15_morphism(reserve_bits=scratch.require_bits).diagonal_tower()
        published = 10**ticks * (_literal(ticks)[0] + 1)
        cases = {
            offset: Fraction(published % 10**cut, 10**cut) if cut > 0 else Fraction(0)
            for offset, cut in (
                (offset, ticks + offset) for offset in (-ticks - 1, -1, 0, 2, 17)
            )
        }

        def original_pow(base: int, exponent: int, modulus: int) -> int:
            return pow(base, exponent, modulus)

        def no_modular_power(*_: int) -> NoReturn:
            raise AssertionError("physical projection rebuilt a modular power")

        with monkeypatch.context() as trap:
            trap.setattr(mahler_diagonal_carry, "pow", no_modular_power, raising=False)
            for offset, expected in cases.items():
                assert (
                    tower.phase(
                        offset,
                        physical=True,
                        max_columns=128,
                        reserve_bits=scratch.require_bits,
                    )
                    == expected
                )
            with pytest.raises(BlockContextBudgetExceeded, match="output budget"):
                tower.phase(
                    129,
                    physical=True,
                    max_columns=128,
                    reserve_bits=scratch.require_bits,
                )

        modulus = 10 ** (ticks + 2)
        assert tower.phase(
            2, max_columns=128, reserve_bits=scratch.require_bits
        ) == Fraction(
            original_pow(15, ticks, modulus) * tower.source % modulus, modulus
        )


def test_physical_diagonal_charges_only_the_demanded_endpoint_suffix() -> None:
    with _issued(256) as (_workspace, carry, scratch):
        tower = carry.x15_morphism(reserve_bits=scratch.require_bits).diagonal_tower()
        charges: list[int] = []

        def limited(bits: int) -> None:
            charges.append(bits)
            if bits > 4096:
                raise BlockContextBudgetExceeded("physical phase scratch budget")

        assert tower.phase(
            2, physical=True, max_columns=300, reserve_bits=limited
        ) == Fraction((_literal(256)[0] + 1) % 100, 100)
        assert charges == [32 * (2 + (256).bit_length() + 64)]
        with pytest.raises(BlockContextBudgetExceeded, match="scratch budget"):
            tower.phase(2, max_columns=300, reserve_bits=limited)


def test_complete_diagonal_width_refuses_before_field_vectors() -> None:
    with _issued(64) as (_workspace, carry, scratch):
        tower = carry.x15_morphism(reserve_bits=scratch.require_bits).diagonal_tower()
        with pytest.raises(BlockContextBudgetExceeded, match="observer budget"):
            tower.packed_field(
                0,
                max_columns=8,
                max_observer_terms=8,
                reserve_bits=scratch.require_bits,
            )


def test_mutated_carry_cannot_issue_x15_or_diagonal_authority() -> None:
    with _issued(8) as (_workspace, carry, scratch):
        object.__setattr__(carry, "innovation", carry.innovation + 1)
        with pytest.raises(ValueError, match="not issued|root image|altered"):
            carry.require_issued()
        with pytest.raises(ValueError, match="not issued|root image|altered"):
            carry.x15_morphism(reserve_bits=scratch.require_bits)


def test_recomputed_self_snapshot_cannot_forge_cold_carry_issuance() -> None:
    ledger = ResourceLedger()
    workspace = AntihydraArithmeticImageWorkspace(ledger, 1, shared_cache=False)
    scratch = RunArithmeticWorkspace.for_ledger(ledger, "nc19-forged-carry-test")
    try:
        origin = workspace.scheduler.source_image_origin(
            workspace, workspace.root_source
        )
        source = workspace.scheduler.source_image_view(workspace, origin)
        with scratch.scope():
            genuine = issued_weighted_carry(
                workspace,
                source,
                workspace.root_action,
                reserve_bits=scratch.require_bits,
            )
            forged = object.__new__(IssuedWeightedCarry)
            for name in (
                "width",
                "residue",
                "delta",
                "minimum",
                "odd_h_steps",
                "gain",
                "denominator",
                "cap_hat",
                "forced_mod4",
                "first_centered_bit",
                "last_centered_bit",
                "_workspace",
                "_source_image",
                "_source",
                "_action",
                "_binding",
                "_centered_source",
                "_projection_payload",
            ):
                object.__setattr__(forged, name, getattr(genuine, name))
            object.__setattr__(forged, "innovation", 3)
            object.__setattr__(forged, "skew", SkewTransfer(3, 3, 2))
            object.__setattr__(forged, "_issuer", object())
            object.__setattr__(forged, "_snapshot", forged.publication_payload())
            with pytest.raises(ValueError, match="not issued"):
                forged.require_issued()
    finally:
        workspace.dispose()


@pytest.mark.parametrize("ticks,places", ((0, 2), (1, 2), (8, 4), (64, 7)))
def test_issued_signed_laurent_cut_yields_next_endpoint_parity(
    ticks: int, places: int
) -> None:
    with _issued(ticks) as (workspace, carry, scratch):
        physical = workspace.endpoint()
        next_endpoint = (3 * physical) // 2
        projection = carry.next_laurent_carry_projection(
            places, reserve_bits=scratch.require_bits
        )
        assert projection.next_endpoint_residue == next_endpoint % 10 ** (places - 1)
        assert projection.next_endpoint_parity == next_endpoint & 1
        assert (
            carry.demanded_next_parity_xor(reserve_bits=scratch.require_bits)
            == next_endpoint & 1
        )


def test_diagonal_field_reuses_the_issued_signed_laurent_cut(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    calls: list[int] = []
    original = X15CarryMorphism.next_laurent_carry_projection

    def counted_projection(
        morphism: X15CarryMorphism,
        places: int,
        *,
        reserve_bits: Callable[[int], None],
    ) -> X15LaurentCarryInProjection:
        calls.append(places)
        return original(morphism, places, reserve_bits=reserve_bits)

    monkeypatch.setattr(
        X15CarryMorphism, "next_laurent_carry_projection", counted_projection
    )
    ticks, columns = 3, 12
    with _issued(ticks) as (_workspace, carry, scratch):
        morphism = carry.x15_morphism(reserve_bits=scratch.require_bits)
        morphism.diagonal_tower().packed_field(
            columns,
            max_columns=32,
            max_observer_terms=32,
            reserve_bits=scratch.require_bits,
            moduli=(99, 101),
        )
    assert calls == [columns - ticks + 1]


def test_diagonal_field_zero_fills_when_signed_shift_exceeds_cut() -> None:
    ticks, columns = 3, 3
    with _issued(ticks) as (_workspace, carry, scratch):
        field = (
            carry.x15_morphism(reserve_bits=scratch.require_bits)
            .diagonal_tower()
            .packed_field(
                columns,
                max_columns=columns,
                max_observer_terms=columns,
                reserve_bits=scratch.require_bits,
                moduli=(),
            )
        )
        assert tuple(
            field.vectors.lane_value(index, "physical_next_digit")
            for index in range(columns)
        ) == (0, 0, 0)


def test_diagonal_field_keeps_bounded_fallback_above_signed_window_cap(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    columns = 4096

    def refuse_window(
        _morphism: X15CarryMorphism,
        _places: int,
        *,
        reserve_bits: Callable[[int], None],
    ) -> X15LaurentCarryInProjection:
        del reserve_bits
        raise AssertionError("window-cap fallback must not request the signed cut")

    monkeypatch.setattr(
        X15CarryMorphism, "next_laurent_carry_projection", refuse_window
    )
    with _issued(0) as (_workspace, carry, scratch):
        field = (
            carry.x15_morphism(reserve_bits=scratch.require_bits)
            .diagonal_tower()
            .packed_field(
                columns,
                max_columns=columns,
                max_observer_terms=columns,
                reserve_bits=scratch.require_bits,
                moduli=(),
            )
        )
        assert tuple(
            field.vectors.lane_value(index, "physical_next_digit") for index in range(3)
        ) == (0, 2, 1)


@pytest.mark.parametrize("ticks", (0, 1, 2, 3, 7, 32))
@pytest.mark.parametrize("columns", (1, 2, 3, 12))
def test_diagonal_unit_clock_uses_same_issued_cut(
    ticks: int, columns: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    from number_compiler.arithmetic.carry import five_factor_cut

    factorizations: list[tuple[int, int]] = []
    original = private_test_attribute(five_factor_cut, "_five_factor")
    assert callable(original)

    def counted(exponent: int, depth: int) -> tuple[int, int, int]:
        factorizations.append((exponent, depth))
        result: object = original(exponent, depth)
        assert isinstance(result, tuple)
        items: tuple[object, ...] = result
        assert len(items) == 3
        a, b, c = items
        assert isinstance(a, int) and isinstance(b, int) and isinstance(c, int)
        return a, b, c

    with _issued(ticks) as (_workspace, carry, scratch):
        morphism = carry.x15_morphism(reserve_bits=scratch.require_bits)
        monkeypatch.setattr(five_factor_cut, "_five_factor", counted)
        field = morphism.diagonal_tower().packed_field(
            columns,
            max_columns=32,
            max_observer_terms=32,
            reserve_bits=scratch.require_bits,
            moduli=(),
        )
        assert field.source_h == 8
        assert field.raw_cut_clock_15_mod_1000 == pow(15, ticks, 1000)
        assert (
            field.raw_cut_clock_15_mod_1000 != ((8 * pow(15, ticks, 1000)) % 1000)
            or ticks >= 3
        )
        assert factorizations == [(ticks, max(columns + 1, 3))]


def test_diagonal_cut_rejects_mismatched_receiving_endpoint() -> None:
    # The signed raw/correction pair must independently land on the issued endpoint.
    with pytest.raises(ArithmeticError, match="raw/physical seam"):
        seam = private_test_attribute(mahler_diagonal_carry, "_seam")
        assert callable(seam)
        seam(4, ticks=3, source=8, endpoint=28, correction=0)
