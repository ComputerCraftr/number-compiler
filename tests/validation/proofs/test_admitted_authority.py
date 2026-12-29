"""Check the operator boundary before any Isabelle process starts."""

import json
from pathlib import Path

import pytest

from devtools.maintenance.admitted_proof.authority import BOUND, authorize, unique


def test_fixed_operator_selection(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    identity = {
        "source": "a" * 40,
        "tree": "b" * 40,
        "base": "c" * 40,
        "pin": "d" * 40,
        "sessions": ["Alpha", "Beta"],
    }
    driver = "e" * 40
    policy = tmp_path / "policy"
    policy.write_text(json.dumps([{**identity, "devtools": driver}]))
    monkeypatch.setenv("NC_PROOF_AUTHORITY", str(policy.resolve()))
    request = {**identity, **BOUND, "root": "/root", "scratch": "/scratch"}
    with pytest.raises(ValueError, match="read-only"):
        authorize(request, False)
    policy.chmod(0o400)
    assert authorize(request, False) == driver
    assert authorize({**request, "receipt": {}}, True) == driver
    for key, value in (
        ("source", "f" * 40),
        ("tree", "e" * 40),
        ("pin", "a" * 40),
        ("sessions", ["Beta"]),
        ("sessions", ["Alpha", "Alpha"]),
        ("threads", 5),
        ("session_timeout", 301),
        ("timeout", 681),
        ("command", "build"),
        ("receipt", {"unauthorized": True}),
    ):
        with pytest.raises(ValueError):
            authorize({**request, key: value}, False)
    with pytest.raises(ValueError, match="duplicate"):
        json.loads('{"source":1,"source":2}', object_pairs_hook=unique)
