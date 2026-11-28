"""Verify exact token snapshots at the harmonic receiving boundary."""

import math
from dataclasses import dataclass
from enum import Enum

import pytest

from number_compiler.sequences.power_numbers import _harmonic_authority as authority


@dataclass(frozen=True)
class Pair:
    left: object
    right: object


class Mode(Enum):
    A = 1


@pytest.mark.parametrize(
    "payload",
    [
        (),
        (None, True, False, -257, 0, 257, "", b"bytes", 1.25),
        (float("nan"), -0.0),
        ((1, (2, 3)), Pair(Mode.A, (b"x", -7))),
    ],
)
def test_snapshot_value_and_structural_tamper(payload: tuple[object, ...]) -> None:
    snapshot = authority.snapshot_harmonic_payload(payload)
    assert authority.harmonic_snapshot_matches(payload, snapshot)
    assert not authority.harmonic_snapshot_matches(payload + (None,), snapshot)
    assert not authority.harmonic_snapshot_matches(
        payload, snapshot._replace(retained_nodes=snapshot.retained_nodes + 1)
    )
    assert not authority.harmonic_snapshot_matches(
        payload, snapshot._replace(retained_bytes=snapshot.retained_bytes - 1)
    )
    root = snapshot.tokens[0]
    tokens = (root._replace(value=len(payload) + 1), *snapshot.tokens[1:])
    assert not authority.harmonic_snapshot_matches(
        payload, snapshot._replace(tokens=tokens)
    )


def test_nan_and_exact_primitive_types() -> None:
    snap = authority.snapshot_harmonic_payload((float("nan"), True, 0))
    assert authority.harmonic_snapshot_matches((math.nan, True, 0), snap)
    assert not authority.harmonic_snapshot_matches((math.nan, 1, 0), snap)
    assert not authority.harmonic_snapshot_matches((math.inf, True, 0), snap)


def test_nested_mutation_is_rejected() -> None:
    item = Pair((2, 4), 8)
    payload = (item,)
    snap = authority.snapshot_harmonic_payload(payload)
    object.__setattr__(item, "left", (2, 5))
    assert not authority.harmonic_snapshot_matches(payload, snap)
