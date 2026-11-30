"""Recursive radix images keep stage identity separate from exact leaf blocks."""

from collections.abc import MutableSequence
from typing import cast

import pytest

from number_compiler.arithmetic.contracts.scoped_handles import ArenaToken
from number_compiler.hashlife.execution.radix_consumer import (
    RadixDivisionAction,
    RadixDivisionActionArena,
    RadixDivisionActionID,
)
from number_compiler.projection.lazy_radix import RadixProjection, collatz_radix_digit
from number_compiler.projection.microblock_cache import MicroblockCache
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.payload_audit import audit_registered_payloads
from number_compiler.sequences.collatz.execution.block_power import PoweredCollatzTerm
from tests.projection.support.radix_stage_images import (
    RadixDivisionImageArena,
    RadixDivisionImageID,
    RadixDivisionInterfaceID,
)


def test_division_images_are_strong_scoped_constant_size_records() -> None:
    ledger = ResourceLedger()
    arena = RadixDivisionImageArena(ledger, 3, 101)
    first = arena.advance(arena.source, 99)
    second = arena.advance(first, 97)
    assert arena.resolve(first).parent == arena.source
    assert arena.resolve(second).parent == first
    assert arena.resolve_interface(arena.interface).radix == 3
    assert not any(
        hasattr(arena.resolve(second), name)
        for name in ("digits", "blocks", "remainder", "quotient", "payload")
    )
    ledger.evict_query_memos()
    assert arena.resolve(second).width == 97
    assert arena.advance(first, 97) == second


@pytest.mark.parametrize("radix", (3, 6, 10, 12))
def test_division_consumer_primitive_is_the_exact_bounded_kernel(radix: int) -> None:
    arena = RadixDivisionActionArena(ResourceLedger(), radix)
    for carry in range(radix):
        for symbol in (0, 1):
            inputs = {
                arena.carry_port.variable: carry,
                arena.symbol_port.variable: symbol,
            }
            total = 2 * carry + symbol
            assert (
                arena.bits.evaluate(
                    arena.primitive_semantics.remainder,
                    inputs,
                )
                == total % radix
            )
            assert (
                arena.bits.evaluate(
                    arena.primitive_semantics.quotient,
                    inputs,
                )
                == total // radix
            )


def test_division_consumer_power_is_canonical_logarithmic_and_scoped() -> None:
    ledger = ResourceLedger()
    arena = RadixDivisionActionArena(ledger, 3)
    powered = arena.power(257)
    assert arena.resolve(powered).exponent == 257
    assert arena.power(257) == powered
    assert len(arena.audit_snapshot().nodes) <= 2 * (257).bit_length() + 1
    foreign = RadixDivisionActionArena(ResourceLedger(), 3)
    for invalid in (
        foreign.primitive,
        powered.local_id,
        True,
        float(powered.local_id),
        RadixDivisionActionID(powered.owner, "other-action", powered.local_id),
    ):
        with pytest.raises((TypeError, ValueError)):
            arena.resolve(cast(RadixDivisionActionID, invalid))


def test_radix_action_semantic_records_are_append_only_and_remain_auditable() -> None:
    ledger = ResourceLedger()
    arena = RadixDivisionActionArena(ledger, 3)
    assert audit_registered_payloads(ledger).forbidden_future_payloads == 0
    with pytest.raises(TypeError, match="append-only"):
        cast(
            MutableSequence[RadixDivisionAction],
            object.__getattribute__(arena, "_nodes"),
        )[0] = RadixDivisionAction(5, 1)
    assert audit_registered_payloads(ledger).forbidden_future_payloads == 0


def test_division_image_ids_reject_foreign_wrong_sort_and_numeric_aliases() -> None:
    first = RadixDivisionImageArena(ResourceLedger(), 3, 7)
    foreign = RadixDivisionImageArena(ResourceLedger(), 3, 7)
    for value in (
        foreign.source,
        first.source.local_id,
        True,
        float(first.source.local_id),
        RadixDivisionInterfaceID(
            first.token, "radix-division-interface", first.source.local_id
        ),
    ):
        with pytest.raises((TypeError, ValueError)):
            first.resolve(cast(RadixDivisionImageID, value))
    stale = RadixDivisionImageID(first.token, "radix-division-image", 99)
    with pytest.raises(ValueError):
        first.resolve(stale)


def test_projection_exposes_no_stage_zero_replay_adapter() -> None:
    ledger = ResourceLedger()
    cache = MicroblockCache(ledger, ArenaToken("test-programs"), lambda _program: None)
    projection = RadixProjection(3, 17, ledger, cache)
    assert not any(
        hasattr(projection, name)
        for name in (
            "_ensure_block_stage",
            "_fill_source_stage",
            "_compute_block_stage",
            "_resolve_division_image",
            "_division_images",
            "_image_bindings",
        )
    )


def test_new_digit_uses_one_provider_observation_without_stage_replay() -> None:
    term = PoweredCollatzTerm(140137, 11)
    assert collatz_radix_digit(term, 3, 5) == 2
    evaluations = term.resource_ledger.counters["radix_provider_digit_evaluations"]
    assert collatz_radix_digit(term, 3, 6) == 0
    assert (
        term.resource_ledger.counters["radix_provider_digit_evaluations"]
        == evaluations + 1
    )
    assert (
        term.resource_ledger.counters.get("radix_microblock_stage_evaluations", 0) == 0
    )
    assert term.resource_ledger.counters.get("radix_microblock_source_fills", 0) == 0
    assert term.resource_ledger.counters["radix_provider_digit_requests"] == 2
    assert term.resource_ledger.counters.get("radix_provider_digit_early_hits", 0) == 0


@pytest.mark.parametrize("radix", (3, 6, 10, 12))
@pytest.mark.validation  # Four-radix public provider integration.
def test_radix_projection_consumes_sealed_provider_without_public_term_replay(
    monkeypatch: pytest.MonkeyPatch,
    radix: int,
) -> None:
    term = PoweredCollatzTerm(140137, 11)
    expected = collatz_radix_digit(term, radix, 2)
    term = PoweredCollatzTerm(140137, 11)

    def forbidden(*_args: object) -> int:
        raise AssertionError("public digit replay")

    monkeypatch.setattr(PoweredCollatzTerm, "digit", forbidden)
    assert collatz_radix_digit(term, radix, 2) == expected
