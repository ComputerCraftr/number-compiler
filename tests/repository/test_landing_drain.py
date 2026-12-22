"""Offline controls for landing priority and failure visibility."""

from itertools import repeat

import pytest

from devtools.checks.landing_drain import DrainBlocked, drain_landing
from devtools.checks.proof_turn import TurnQuarantined, TurnTimedOut


def test_fast_landing_finishes_before_next_candidate() -> None:
    events = list(
        drain_landing(("a", "b"), (), lambda _item, _lane, _attempt: "accepted")
    )
    assert [(e.item, e.lane, e.outcome) for e in events] == [
        ("a", "landing", "accepted"),
        ("b", "landing", "accepted"),
    ]


def test_slow_landing_keeps_priority_with_bounded_research_fairness() -> None:
    def run(item: str, _lane: str, attempt: int) -> str:
        return "prebuilt" if item == "slow" and attempt < 9 else "accepted"

    events = list(drain_landing(("slow", "next"), ("r1", "r2"), run))
    assert [e.item for e in events] == [
        "slow",
        "slow",
        "slow",
        "slow",
        "r1",
        "slow",
        "slow",
        "slow",
        "slow",
        "r2",
        "slow",
        "slow",
        "next",
    ]
    assert [e.outcome for e in events if e.item == "slow"] == ["prebuilt"] * 9 + [
        "accepted"
    ]


def test_timeout_retries_without_discard_and_stops_when_exhausted() -> None:
    def timeout(_item: str, _lane: str, _attempt: int) -> str:
        raise TurnTimedOut("bounded")

    drain = drain_landing(("gate", "later"), ("research",), timeout, timeout_retries=1)
    events = [next(drain), next(drain)]
    assert [(e.item, e.outcome, e.retrying) for e in events] == [
        ("gate", "timeout", True),
        ("gate", "timeout", False),
    ]
    with pytest.raises(DrainBlocked) as blocked:
        next(drain)
    assert blocked.value.landing == (("gate", 2, 2), ("later", 0, 0))
    assert blocked.value.research == (("research", 0, 0),)

    def recovered(_item: str, _lane: str, attempt: int) -> str:
        return "timeout" if attempt == 0 else "accepted"

    events = list(drain_landing(("gate", "later"), (), recovered))
    assert [(e.item, e.outcome) for e in events] == [
        ("gate", "timeout"),
        ("gate", "accepted"),
        ("later", "timeout"),
        ("later", "accepted"),
    ]


def test_failed_and_incomplete_landing_do_not_advance() -> None:
    drain = drain_landing(("bad", "later"), (), lambda _item, _lane, _attempt: "failed")
    event = next(drain)
    assert (event.item, event.outcome) == ("bad", "failed")
    with pytest.raises(DrainBlocked) as blocked:
        next(drain)
    assert blocked.value.landing == (("bad", 1, 0), ("later", 0, 0))
    with pytest.raises(ValueError, match="accepted receipt"):
        list(drain_landing(("bad",), (), lambda _item, _lane, _attempt: "completed"))
    drain = drain_landing(
        ("slow", "later"), (), lambda _item, _lane, _attempt: "prebuilt", max_turns=2
    )
    events = [next(drain), next(drain)]
    assert [(e.item, e.retrying) for e in events] == [("slow", True), ("slow", False)]
    with pytest.raises(DrainBlocked) as blocked:
        next(drain)
    assert blocked.value.landing == (("slow", 2, 0), ("later", 0, 0))

    def advancing(_item: str, _lane: str, attempt: int) -> str:
        return "progress" if attempt == 0 else "accepted"

    events = list(drain_landing(("first", "next"), (), advancing))
    assert [e.item for e in events] == ["first", "first", "next", "next"]


def test_quarantine_propagates_without_running_another_turn() -> None:
    seen: list[str] = []

    def run(item: str, _lane: str, _attempt: int) -> str:
        seen.append(item)
        raise TurnQuarantined("unconfirmed retirement")

    with pytest.raises(TurnQuarantined):
        list(drain_landing(("bad", "later"), ("research",), run))
    assert seen == ["bad"]


def test_research_timeout_preserves_active_landing_and_unfinished_gate() -> None:
    def run(_item: str, lane: str, _attempt: int) -> str:
        return "prebuilt" if lane == "landing" else "timeout"

    drain = drain_landing(("landing", "next"), ("research",), run, timeout_retries=0)
    events = [next(drain) for _ in range(5)]
    assert [event.item for event in events] == ["landing"] * 4 + ["research"]
    with pytest.raises(DrainBlocked) as blocked:
        next(drain)
    assert blocked.value.landing == (("landing", 4, 0), ("next", 0, 0))
    assert blocked.value.research == (("research", 1, 1),)


def test_invalid_limits_and_unknown_outcome_are_refused() -> None:
    for kwargs in (
        {"max_turns": 0},
        {"timeout_retries": -1},
        {"landing_turns_per_research": 1},
        {"landing_turns_per_research": 5},
    ):
        with pytest.raises(ValueError, match="limits"):
            list(
                drain_landing(
                    ("x",), (), lambda _item, _lane, _attempt: "accepted", **kwargs
                )
            )
    with pytest.raises(ValueError, match="unknown"):
        list(drain_landing(("x",), (), lambda _item, _lane, _attempt: "green"))
    with pytest.raises(ValueError, match="job limit"):
        list(drain_landing(repeat("x"), (), lambda _item, _lane, _attempt: "accepted"))
