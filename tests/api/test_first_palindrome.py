"""Bounded palindrome events through the public parser and execution owners."""

import json
from itertools import groupby

import pytest

from number_compiler.api import (
    FirstPalindromeQuery,
    NumberCompiler,
    ReverseAddTermQuery,
)
from number_compiler.api.bank_observation import reverse_carry_gram_packet
from number_compiler.api.cli import main
from number_compiler.api.number_api import PoweredReverseAddTermPayload
from number_compiler.arithmetic.contracts.unresolved_term import UnresolvedSequenceTerm
from number_compiler.resources.metric_keys.reverse_add import (
    REVERSE_Q19_INVERSE_SEPARATOR_SOURCE_NODES,
)
from number_compiler.sequences.reverse_add.execution import q19_event_spans
from number_compiler.sequences.reverse_add.execution.q19_broadword_publisher import (
    PackedQ19,
)


@pytest.mark.parametrize(
    ("family", "seed", "horizon", "arrival"),
    (
        ("reverse-add", 92, 1, 1),
        ("reverse-add", 98, 1, None),
        ("reverse-add", 196, 0, None),
        ("2rev10", 0, 1, 1),
        ("2rev10", 22, 0, None),
        ("2rev10", 903939, 64, None),
    ),
)
def test_positive_generation_interval(
    capsys: pytest.CaptureFixture[str],
    family: str,
    seed: int,
    horizon: int,
    arrival: int | None,
) -> None:
    assert (
        main(
            [
                family,
                "--seed",
                str(seed),
                "--first-palindrome-within",
                str(horizon),
                "--format",
                "json",
            ]
        )
        == 0
    )
    packet = json.loads(capsys.readouterr().out)
    assert packet["info"]["first-palindrome-within"] == {
        "first_generation": arrival,
        "searched_through": horizon if arrival is None else arrival,
    }
    assert packet.get("error") is None


def test_source_budget_refusal_and_decimal_admission() -> None:
    assert (
        main(
            [
                "2rev10",
                "--seed",
                "7",
                "--first-palindrome-within",
                "10",
                "--max-steps",
                "0",
            ]
        )
        == 2
    )
    assert (
        main(
            [
                "reverse-add",
                "--seed",
                "7",
                "--first-palindrome-within",
                "0",
                "--base",
                "2",
            ]
        )
        == 2
    )
    query = FirstPalindromeQuery(ReverseAddTermQuery(0, seed=29), 1)
    assert NumberCompiler().first_palindrome(query) == 1


def test_long_search_can_finish_before_prefix_budget(
    capsys: pytest.CaptureFixture[str],
) -> None:
    assert (
        main(["reverse-add", "--seed", "92", "--first-palindrome-within", "1000000"])
        == 0
    )
    assert capsys.readouterr().out.strip() == "1"


@pytest.mark.parametrize("changed_pair", (False, True))
def test_palindrome_reuses_an_issued_outer_eighteen_source(
    monkeypatch: pytest.MonkeyPatch, changed_pair: bool
) -> None:
    # An alternating 4097-digit source is long enough to justify the
    # inverse-birth fold, with the original outer sum and odd center.
    word = "90" * 2048 + "9"
    if changed_pair:
        word = word[:8] + "09" + word[10:]
    seed = int(word)
    first = seed + int(word[::-1])
    first_word = str(first)
    second = first + int(first_word[::-1])
    assert first_word != first_word[::-1]
    expected = 2 if str(second) == str(second)[::-1] else None
    assert expected == (None if changed_pair else 2)

    compiler = NumberCompiler(shared_cache=False)
    source = ReverseAddTermQuery(0, seed=seed)
    payload = compiler.project(source).payload
    assert isinstance(payload, PoweredReverseAddTermPayload)
    reverse_carry_gram_packet(payload.term)
    ledger = payload.term.resource_ledger
    before_nodes = ledger.counters.get(REVERSE_Q19_INVERSE_SEPARATOR_SOURCE_NODES, 0)
    scan = q19_event_spans.scan_palindrome_span
    scan_calls: list[int] = []

    def observed_scan(frame: PackedQ19, span: int) -> int | PackedQ19:
        scan_calls.append(span)
        return scan(frame, span)

    monkeypatch.setattr(q19_event_spans, "scan_palindrome_span", observed_scan)
    assert compiler.first_palindrome(FirstPalindromeQuery(source, 2)) == expected
    assert scan_calls == ([2] if changed_pair else [])
    if not changed_pair:
        assert (
            ledger.counters[REVERSE_Q19_INVERSE_SEPARATOR_SOURCE_NODES] > before_nodes
        )
        workspace = payload.term.source_workspace()
        with monkeypatch.context() as guard:
            guard.setattr(workspace.adapter, "_q19_source", object())
            with pytest.raises(ValueError, match="source owner binding changed"):
                compiler.first_palindrome(FirstPalindromeQuery(source, 2))
        monkeypatch.setattr(q19_event_spans, "DEFAULT_EVENT_STEP_BUDGET", 1)
        with pytest.raises(UnresolvedSequenceTerm):
            compiler.first_palindrome(FirstPalindromeQuery(source, 2))
        assert scan_calls == [1]


def test_complementary_runs_keep_bounded_no_hit_and_literal_endpoint(
    capsys: pytest.CaptureFixture[str],
) -> None:
    run = 81
    source = "9" * run + "1" * (2 * run) + "7" * run
    value = int(source)
    query = FirstPalindromeQuery(ReverseAddTermQuery(0, seed=value), run // 2)
    assert NumberCompiler().first_palindrome(query) is None
    for tick in range(1, 42):
        value += int(str(value)[::-1])
        if tick <= run // 2:
            assert str(value) != str(value)[::-1]
    assert len(str(value)) == 342
    assert value % 1_000_000_007 == 872_962_775
    assert value % 998_244_353 == 386_152_749
    assert main(["reverse-add", "--seed", source, "--nth", "41"]) == 0
    assert capsys.readouterr().out.strip() == str(value)


def test_complementary_run_phases_survive_bounded_physical_steps() -> None:
    for run in range(3, 13):
        value = int("9" * run + "1" * (2 * run) + "7" * run)
        for tick in range(run // 2):
            digits = str(value)
            pairs = (int(a) + int(b) for a, b in zip(digits, digits[::-1], strict=True))
            phase = (2 * pow(2, tick, 18)) % 18
            longest: dict[int, int] = {}
            for symbol, group in groupby(pairs):
                longest[symbol] = max(longest.get(symbol, 0), sum(1 for _ in group))
            assert min(longest.get(phase, 0), longest.get(18 - phase, 0)) >= (
                run - 2 * tick
            )
            # This is the predecessor of positive tick `tick + 1`. Its
            # high complementary pair violates both palindrome preimages.
            high = max(phase, 18 - phase)
            assert high in (10, 14, 16) and longest[high] > 0
            value += int(digits[::-1])
            assert str(value) != str(value)[::-1]


def test_partial_interval_stays_unresolved(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    from number_compiler.sequences.reverse_add.execution import q19_event_spans

    monkeypatch.setattr(q19_event_spans, "DEFAULT_EVENT_STEP_BUDGET", 4)
    assert (
        main(
            [
                "reverse-add",
                "--seed",
                "196",
                "--first-palindrome-within",
                "5",
                "--format",
                "json",
            ]
        )
        == 3
    )
    packet = json.loads(capsys.readouterr().out)
    assert packet["value"] is None
    assert packet["error"]["certified_max_index"] == 4
    assert not packet["info"]


def test_uncached_search_disposes_issuer_on_cancellation(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.api import DoubleReverseTermQuery
    from number_compiler.sequences.double_reverse.power import DoubleReverseTerm

    terms: list[DoubleReverseTerm] = []

    def cancel(term: DoubleReverseTerm, horizon: int) -> int:
        terms.append(term)
        raise KeyboardInterrupt

    monkeypatch.setattr(DoubleReverseTerm, "first_palindrome_within", cancel)
    query = FirstPalindromeQuery(DoubleReverseTermQuery(0, seed=17), 6)
    with pytest.raises(KeyboardInterrupt):
        NumberCompiler(max_cached_terms=0).first_palindrome(query)
    assert len(terms) == 1
    with pytest.raises(ValueError, match="disposed|closed"):
        terms[0].check_open()
