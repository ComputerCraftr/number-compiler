"""Source-bound selected H bands on the existing five-reverse opt-in."""

from unittest.mock import patch

import pytest

from number_compiler.arithmetic.carry import padded_h_selected_band
from number_compiler.arithmetic.carry.padded_h_port_events import PaddedHFinalPortDemand
from number_compiler.arithmetic.carry.reflected_h_power import padded_h_execute_slp
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import arithmetic_carry as carry_keys
from number_compiler.resources.metric_keys import five_reverse as keys
from number_compiler.sequences.five_reverse.term import FiveReverseTerm
from tests.support.reflected_staircase import literal_five_band


def test_issued_h_band_uses_actual_source_and_one_h_execution(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS", "1")
    source = (
        "512966670"
        + "3" * 25
        + "2970" * 20
        + "202"
        + "1" * 25
        + ("7" + "33516483" * 50)[::-1]
    )
    changed = list(source)
    changed[129] = "2"
    observed: list[tuple[int, ...]] = []
    for word in (source, "".join(changed)):
        seed = int(word[::-1])
        term = FiveReverseTerm(seed, 12, max_state_bits=8192)
        try:
            with (
                patch.object(
                    padded_h_selected_band,
                    "padded_h_execute_slp",
                    wraps=padded_h_execute_slp,
                ) as execute,
                patch.object(
                    PaddedHFinalPortDemand,
                    "capture",
                    side_effect=AssertionError("unexpected port capture"),
                ),
                patch.object(
                    FiveReverseTerm,
                    "_endpoint_value",
                    side_effect=AssertionError("unexpected endpoint replay"),
                ),
            ):
                actual = term.read_digit_band(114, 21)
            assert execute.call_count == 1
            assert actual == literal_five_band(seed, 12, 114, 21)
            assert not term.has_cached_endpoint()
            counts = term.resource_ledger.counters
            assert counts[keys.FIVE_REVERSE_ISSUED_H_BAND_HITS] == 1
            assert counts[keys.FIVE_REVERSE_ISSUED_H_BAND_WORK] > 21
            assert counts[carry_keys.REFLECTED_H_PRIMITIVE_TRANSITIONS] > 0
            assert not counts.get(keys.FIVE_REVERSE_ISSUED_H_BAND_FALLBACKS, 0)
            observed.append(actual)
        finally:
            term.dispose()
    assert observed[0][:15] == observed[1][:15]
    assert observed[0][15:] != observed[1][15:]


def test_issued_h_band_reads_unaligned_predecessor_without_port_capture(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS", "1")
    term = FiveReverseTerm(57, 13, max_state_bits=512)
    try:
        with (
            patch.object(
                padded_h_selected_band,
                "padded_h_execute_slp",
                wraps=padded_h_execute_slp,
            ) as execute,
            patch.object(
                FiveReverseTerm,
                "_endpoint_value",
                side_effect=AssertionError("unexpected endpoint replay"),
            ),
        ):
            actual = term.read_digit_band(0, 5)
        assert execute.call_count == 1
        assert actual == literal_five_band(57, 13, 0, 5)
        counts = term.resource_ledger.counters
        assert counts[keys.FIVE_REVERSE_ISSUED_H_BAND_HITS] == 1
        assert counts[keys.FIVE_REVERSE_ISSUED_H_BAND_WORK] >= 5
        assert counts[carry_keys.REFLECTED_H_PRIMITIVE_TRANSITIONS] > 0
        assert not counts.get(keys.FIVE_REVERSE_ISSUED_H_BAND_FALLBACKS, 0)
    finally:
        term.dispose()


@pytest.mark.parametrize("constrained", (False, True))
def test_issued_h_band_preserves_default_and_ledger_caps(
    monkeypatch: pytest.MonkeyPatch,
    constrained: bool,
) -> None:
    if constrained:
        monkeypatch.setenv("NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS", "1")
    else:
        monkeypatch.delenv("NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS", raising=False)
    term = FiveReverseTerm(
        123456789,
        13,
        max_state_bits=512,
        max_context_nodes=100000 if constrained else None,
    )
    try:
        with patch.object(
            padded_h_selected_band,
            "issued_five_direct_band",
            side_effect=AssertionError("unexpected issued H path"),
        ):
            assert term.read_digit_band(0, 5) == literal_five_band(123456789, 13, 0, 5)
        assert not term.resource_ledger.counters.get(
            keys.FIVE_REVERSE_ISSUED_H_BAND_HITS, 0
        )
    finally:
        term.dispose()


def test_issued_h_band_rechecks_live_source_after_execution(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS", "1")
    term = FiveReverseTerm(123456789, 13, max_state_bits=512)
    original = padded_h_selected_band.issued_five_direct_band

    def change_owner(
        seed: int,
        generation: int,
        start: int,
        count: int,
        *,
        ledger: ResourceLedger,
        scratch_owner: int,
        max_state_bits: int,
        max_projection_work: int | None,
    ) -> padded_h_selected_band.IssuedFiveBand:
        result = original(
            seed,
            generation,
            start,
            count,
            ledger=ledger,
            scratch_owner=scratch_owner,
            max_state_bits=max_state_bits,
            max_projection_work=max_projection_work,
        )
        term.seed += 1
        return result

    try:
        with patch.object(
            padded_h_selected_band, "issued_five_direct_band", change_owner
        ):
            with pytest.raises(ValueError, match="binding changed"):
                term.read_digit_band(0, 5)
        assert not term.resource_ledger.counters.get(
            keys.FIVE_REVERSE_ISSUED_H_BAND_HITS, 0
        )
    finally:
        term.seed = 123456789
        term.dispose()
