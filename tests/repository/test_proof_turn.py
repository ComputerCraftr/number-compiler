"""Bounded proof turns keep cold dependency work separate from acceptance."""

from dataclasses import replace
from pathlib import Path

import pytest

from devtools.checks.isabelle_registry import select_proof_sessions
from devtools.checks.isabelle_syntax import session_dependency_closure
from devtools.checks.proof_turn import Job, frontier, rotate


def test_rotate_skips_empty_lanes_and_resumes() -> None:
    assert list(rotate(((1, 4, 6), (), (2, 5), (3,)))) == [1, 2, 3, 4, 5, 6]


def test_one_cold_root_cannot_authorize_its_whole_closure() -> None:
    root = Path(__file__).resolve().parents[2]
    job = Job(root, "bad", root, root, ("Double_Reverse_Seed1_Readout",))
    sessions, roots, _ = select_proof_sessions(root / "proofs/isabelle", job.roots)
    cold = session_dependency_closure(sessions, roots)
    assert len(cold) > 3
    parents = {s.name: s.parent for s in sessions}
    chain = [roots[0]]
    while parents[chain[-1]] in parents:
        chain.append(parents[chain[-1]])
    assert len(chain) > 1
    assert frontier(job, tuple(chain)).roots == (chain[-1],)
    assert frontier(job, tuple(chain[:-1])).roots == (chain[-2],)
    for bad in ((), ("unknown",)):
        with pytest.raises(ValueError):
            frontier(job, bad)
    assert "proof-preflight" in job.argv(probe=True)
    assert "proof-release" in replace(job, roots=(), release=True).argv(probe=False)
    with pytest.raises(ValueError, match="require explicit"):
        replace(job, release=True).check()
    with pytest.raises(ValueError, match="stale"):
        job.check()


def test_timeout_resumes_behind_short_turn_and_preserves_first_batch() -> None:
    from devtools.checks.proof_turn import TurnQuarantined, TurnTimedOut, serve

    def worker(name: str, attempt: int) -> str:
        if name == "long" and attempt == 0:
            raise TurnTimedOut
        if name == "bad":
            raise TurnQuarantined
        return "accepted"

    assert list(serve(["long", "short"], worker)) == [
        ("long", "timeout"),
        ("short", "accepted"),
        ("long", "accepted"),
    ]
    with pytest.raises(TurnQuarantined):
        list(serve(["bad", "short"], worker))
    assert list(serve(["cold"], lambda _item, _attempt: "prebuilt", max_turns=2)) == [
        ("cold", "prebuilt"),
        ("cold", "exhausted"),
    ]
