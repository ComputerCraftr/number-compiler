"""Source-issued three-tick edge guard and its open-ring consumer."""

from __future__ import annotations

import json

import pytest

from number_compiler.api import cli
from number_compiler.arithmetic.fields.radix import digits_lsd
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.reverse_add.admission import q19_border_control
from number_compiler.sequences.reverse_add.execution.q19_output import (
    ReversePairQ19OutputOwner,
)


def _literal_words(value: int) -> list[str]:
    words = [str(value)]
    for _ in range(3):
        value += int(words[-1][::-1])
        words.append(str(value))
    return words


def test_source_guard_101_matches_literal_and_existing_border_relation(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def use_general_relation(*_args: object, **_kwargs: object) -> None:
        return None

    for value in range(100, 1000):
        digits = digits_lsd(value, 10)
        if not 14 <= digits[0] + digits[-1] <= 17:
            continue
        ledger = ResourceLedger()
        owner = ReversePairQ19OutputOwner(ledger, digits, base=10)
        try:
            words = _literal_words(value)
            growth = tuple(
                len(following) - len(previous)
                for previous, following in zip(words[:-1], words[1:], strict=True)
            )
            certificate = owner.certify_border_growth(
                owner.initial, steps=3, window_digits=1, max_states=100
            )
            assert certificate.growth_word == growth == (1, 0, 1)
            assert certificate.final_width == len(words[-1])
            assert certificate.source_pair_inspections == 0
            # Give the general relation its own source so the issued shortcut
            # cannot answer this request from the registry.
            other_ledger = ResourceLedger()
            other = ReversePairQ19OutputOwner(other_ledger, digits, base=10)
            try:
                with monkeypatch.context() as general:
                    general.setattr(
                        q19_border_control, "try_issue_growth_101", use_general_relation
                    )
                    generic = other.certify_border_growth(
                        other.initial, steps=3, window_digits=1, max_states=100
                    )
                assert generic.growth_word == growth
                assert generic.final_width == len(words[-1])
                for issued in (certificate, generic):
                    assert all(pair is not None for pair in issued.outer_pairs[:2])
                    assert all(tile is not None for tile in issued.window_tiles[:2])
                    for word, pair, tile in zip(
                        words, issued.outer_pairs, issued.window_tiles, strict=True
                    ):
                        expected = (int(word[0]), int(word[-1]))
                        if pair is not None:
                            assert pair == expected
                        if tile is not None:
                            assert (tile.k, tile.high, tile.low) == (1, *expected)
            finally:
                other.dispose()
                assert other_ledger.nodes == other_ledger.entries == 0
        finally:
            owner.dispose()
            assert ledger.nodes == ledger.entries == 0


def test_source_guard_101_cli_uses_no_border_frontier(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    def forbidden(*_args: object, **_kwargs: object) -> object:
        raise AssertionError("the admitted source opened the border frontier")

    monkeypatch.setattr(q19_border_control, "_certify_reserved", forbidden)
    assert (
        cli.main(
            [
                "reverse-add",
                "--seed",
                "599",
                "--nth",
                "3",
                "--no-value",
                "--info",
                "temporal.open-ring",
                "--spatial-bank-morphism-count",
                "1",
                "--format",
                "json",
            ]
        )
        == 0
    )
    packet = json.loads(capsys.readouterr().out)
    ring = packet["info"]["temporal.open-ring"]
    assert ring["status"] == "available"
    assert ring["widths"] == [3, 4, 4, 5]


@pytest.mark.parametrize(("seed", "max_states"), [(59, 100), (599, 1), (500999, 2)])
def test_source_guard_keeps_state_budget_refusal(seed: int, max_states: int) -> None:
    ledger = ResourceLedger()
    owner = ReversePairQ19OutputOwner(ledger, digits_lsd(seed, 10), base=10)
    try:
        with pytest.raises(q19_border_control.BoundaryControlNotAuthorized):
            owner.certify_border_growth(
                owner.initial, steps=3, window_digits=1, max_states=max_states
            )
    finally:
        owner.dispose()
        assert ledger.nodes == ledger.entries == 0
