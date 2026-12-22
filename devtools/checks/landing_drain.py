"""Offline, bounded scheduling of one landing candidate at a time.

A turn callback must enforce the existing lease, deadline and retirement
rules, and may report acceptance only after the existing receipt verifier
passes. This module schedules results; it never issues acceptance evidence.
"""

from __future__ import annotations

from collections import deque
from collections.abc import Callable, Iterable, Iterator
from dataclasses import dataclass
from itertools import islice
from typing import Generic, Literal, TypeVar

from devtools.checks.proof_turn import TurnTimedOut

T = TypeVar("T")
Lane = Literal["landing", "research"]
_MAX_JOBS = 4096


class DrainBlocked(RuntimeError):
    """A gate did not finish; the original pending work remains available."""

    def __init__(
        self,
        outcome: str,
        lane: Lane,
        item: object,
        landing: tuple[tuple[object, int, int], ...],
        research: tuple[tuple[object, int, int], ...],
    ) -> None:
        super().__init__(f"{lane} gate blocked: {outcome}")
        self.outcome = outcome
        self.lane = lane
        self.item = item
        self.landing = landing
        self.research = research


@dataclass(frozen=True, slots=True)
class DrainEvent(Generic[T]):
    item: T
    lane: Lane
    attempt: int
    outcome: str
    retrying: bool


@dataclass(frozen=True, slots=True)
class _Pending(Generic[T]):
    item: T
    attempt: int = 0
    timeouts: int = 0


def _bounded_queue(items: Iterable[T]) -> deque[_Pending[T]]:
    pending = tuple(islice(items, _MAX_JOBS + 1))
    if len(pending) > _MAX_JOBS:
        raise ValueError("landing-drain queue exceeds its job limit")
    return deque(_Pending(item) for item in pending)


def drain_landing(
    landing: Iterable[T],
    research: Iterable[T],
    execute: Callable[[T, Lane, int], str],
    *,
    max_turns: int = 256,
    timeout_retries: int = 1,
    landing_turns_per_research: int = 4,
) -> Iterator[DrainEvent[T]]:
    """Drain each landing candidate through acceptance before taking the next.

    At most one research turn runs after each bounded group of landing turns.
    A clean timeout is retried only within the specified limits. A final
    timeout, turn-limit exhaustion, failure or quarantine stops the drain.
    Exhaust the iterator to receive ``DrainBlocked`` with the pending queues
    and their attempt/timeout counts. Neither an incomplete event nor that
    exception implies acceptance.
    """
    if (
        type(max_turns) is not int
        or max_turns < 1
        or type(timeout_retries) is not int
        or timeout_retries < 0
        or type(landing_turns_per_research) is not int
        or landing_turns_per_research != 4
    ):
        raise ValueError("invalid landing-drain limits")
    land = _bounded_queue(landing)
    background = _bounded_queue(research)
    landing_streak = 0
    while land or background:
        use_research = bool(background) and (
            not land or landing_streak >= landing_turns_per_research
        )
        lane: Lane = "research" if use_research else "landing"
        queue = background if use_research else land
        pending = queue.popleft()
        try:
            outcome = execute(pending.item, lane, pending.attempt)
        except TurnTimedOut:
            outcome = "timeout"
        if outcome not in {
            "accepted",
            "completed",
            "prebuilt",
            "progress",
            "timeout",
            "failed",
        }:
            raise ValueError("unknown landing-drain outcome")
        if lane == "landing" and outcome == "completed":
            raise ValueError("landing completion requires an accepted receipt")
        if use_research:
            landing_streak = 0
        else:
            landing_streak += 1
        failures = pending.timeouts + int(outcome == "timeout")
        needs_retry = outcome in {"prebuilt", "progress", "timeout"}
        retry = (
            needs_retry
            and pending.attempt + 1 < max_turns
            and failures <= timeout_retries
        )
        blocked = outcome == "failed" or (needs_retry and not retry)
        if retry:
            successor = _Pending(pending.item, pending.attempt + 1, failures)
            if use_research:
                queue.append(successor)
            else:
                queue.appendleft(successor)
        elif blocked:
            queue.appendleft(_Pending(pending.item, pending.attempt + 1, failures))
        yield DrainEvent(pending.item, lane, pending.attempt, outcome, retry)
        if blocked:
            raise DrainBlocked(
                outcome,
                lane,
                pending.item,
                tuple((job.item, job.attempt, job.timeouts) for job in land),
                tuple((job.item, job.attempt, job.timeouts) for job in background),
            )
