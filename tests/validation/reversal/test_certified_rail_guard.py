"""Exercise admission and position arithmetic with synthetic test-only data."""

import json
from hashlib import sha256

import pytest

from number_compiler.sequences.double_reverse.certified_rail_guard import (
    decode_export,
    load_registered,
)


def test_checked_export_is_packaged() -> None:
    rail = load_registered()
    assert rail is not None
    assert rail.lookup(1, 2223, 108) is None
    assert rail.lookup(1, 2224, 1003) == 1
    assert rail.lookup(1, 2799, 108) == 9
    assert rail.lookup(1, 2800, 1291) == 1


def test_decoder_and_coordinate_arithmetic() -> None:
    payload = json.dumps(
        {
            "schema": 1,
            "seed": 1,
            "rail": "complementary",
            "cut": 109,
            "entry_tick": 2224,
            "phase_origin": 2224,
            "coordinates": "one_based_msd_even_lsd_odd",
            "width": 1112,
            "period": 576,
            "births": "10" * 288,
            "digits": "0123456789" * 57 + "012345",
        }
    ).encode()
    rail = decode_export(payload, sha256(payload).hexdigest())
    assert rail.lookup(1, 2224, 1003) == 0
    assert rail.lookup(1, 2225, 108) == 1
    assert rail.lookup(1, 2226, 1004) == 2
    assert rail.lookup(1, 2800, 1291) == 0
    assert rail.lookup(1, 2224, 1004) is None
    assert rail.lookup(196, 2224, 1003) is None
    with pytest.raises(ValueError, match="unregistered"):
        decode_export(payload, "0" * 64)


def test_funded_cut_uses_only_checked_digit(monkeypatch: pytest.MonkeyPatch) -> None:
    from number_compiler.sequences.double_reverse import translated_source
    from number_compiler.sequences.double_reverse.power import DoubleReverseTerm

    def unexpected(*args: object) -> tuple[int, ...]:
        raise AssertionError("fallback reached")

    monkeypatch.setattr(translated_source, "read_digit_band", unexpected)
    term = DoubleReverseTerm(1, 2224, max_state_bits=32768)
    try:
        monkeypatch.setenv("NUMBER_COMPILER_ENABLE_SEED1_CUT109", "1")
        assert term.read_digit_band(1003, 1) == (1,)
        for start, count in ((1002, 1), (1003, 2)):
            with pytest.raises(AssertionError, match="fallback reached"):
                term.read_digit_band(start, count)
        monkeypatch.delenv("NUMBER_COMPILER_ENABLE_SEED1_CUT109")
        with pytest.raises(AssertionError, match="fallback reached"):
            term.read_digit_band(1003, 1)
    finally:
        term.dispose()
