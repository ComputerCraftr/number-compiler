"""Bind the developer closure to one exact row from an installed build."""

from __future__ import annotations

import os
import sys
from dataclasses import replace
from hashlib import sha256
from pathlib import Path
from runpy import run_path
from unittest.mock import patch

from number_compiler.resources.metric_keys import double_reverse as keys
from number_compiler.sequences.double_reverse import temporal_carry_spacetime as native
from number_compiler.sequences.double_reverse.power import DoubleReverseTerm
from number_compiler.sequences.double_reverse.temporal_hashlife import (
    DoubleReverseTemporalHashlife,
)


def literal_label(
    word: str, growth: int, cut: int
) -> tuple[tuple[int, int], tuple[int, int], int, int, int]:
    high_left, high_right = int(word[cut - 2]), int(word[cut - 1])
    low_left, low_right = int(word[growth - cut]), int(word[growth - cut - 1])
    return (
        (low_left, low_right),
        (high_left, high_right),
        int(high_left >= 5),
        int(low_right >= 5),
        growth,
    )


def test_source() -> None:
    # Load only the developer verifier by path. Number Compiler itself must come
    # from the wheel, and the verifier is unavailable to the installed runtime.
    proof = run_path(
        str(
            Path(__file__).resolve().parents[3]
            / "devtools/experiments/double_reverse/reflected_boundary_closure.py"
        )
    )
    old_limit = sys.get_int_max_str_digits()
    sys.set_int_max_str_digits(0)
    try:
        value = 1
        snapshots: dict[int, tuple[str, int]] = {}
        for tick in range(11685):
            word = str(value)
            value = 2 * int(word[::-1])
            if tick in (9956, 9967, 11684):
                snapshots[tick] = word, len(str(value)) - len(word)
    finally:
        sys.set_int_max_str_digits(old_limit)
    literal, _ = snapshots[9967]
    here, later = snapshots[9956], snapshots[11684]
    assert literal_label(*here, 415) == literal_label(*later, 415)
    assert literal_label(*here, 416) == ((6, 4), (3, 0), 0, 0, 1)
    assert literal_label(*later, 416) == ((6, 4), (3, 5), 0, 0, 1)
    mode = sys.argv[1] if len(sys.argv) > 1 else "native"
    if mode == "native":
        os.environ["NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY"] = "1"
        os.environ["NUMBER_COMPILER_ENABLE_REV10_DENSE"] = "1"
    elif mode != "pure":
        raise ValueError("unknown installed wheel mode")
    with DoubleReverseTerm(1, 9956, max_steps=12000, max_state_bits=24000) as term:
        term.prepare_endpoint()
        counters = term.resource_ledger.counters
        counted = (
            keys.DOUBLE_REVERSE_HASHLIFE_CONES,
            keys.DOUBLE_REVERSE_HASHLIFE_TILE_SELECTIONS,
            keys.DOUBLE_REVERSE_NATIVE_DENSE_ENDPOINTS,
        )
        before = tuple(counters.get(key, 0) for key in counted)
        if mode == "native":
            assert before[-1] > 0, "source control requires the native wheel"
        else:
            assert before[-1] == 0, "pure wheel selected a native endpoint"
        with (
            patch.object(
                DoubleReverseTerm, "prepare_endpoint", side_effect=AssertionError
            ),
            patch.object(
                DoubleReverseTemporalHashlife, "_cone_step", side_effect=AssertionError
            ),
            patch.object(native, "_reflected_kernel", side_effect=AssertionError),
        ):
            roots = proof["issued_boundary_roots"](term, 434)
            assert (roots.width, roots.phase) == (4978, 0)
            # Independent literal snapshots at 9956 and 9957.
            assert sha256(roots.current_low).hexdigest() == (
                "fd24ed760892dfc0af70a8f533acfd586ef6bb1cad79e6a81b0659697c51ffa5"
            )
            assert sha256(roots.following_low).hexdigest() == (
                "bc62bde10e16a3f57c7dc7c7f1b999921da102f8889f8e1fb42ddcbf44dc049b"
            )
            candidate = proof["candidate_reflected_period"](
                roots.current_low,
                roots.following_low,
                max_states=10000,
                max_period=2048,
            )
            assert candidate == 1728
            checked = proof["close_reflected_boundary"](
                roots.current_low,
                roots.following_low,
                width=415,
                period=candidate,
                max_states=20000,
                max_edges=200000,
            )
            assert checked.ends(9967 - 9956) == checked.ends(11695 - 9956)
            assert sum(checked.physical_growth) == 864
            try:
                proof["close_reflected_boundary"](
                    roots.current_low,
                    roots.following_low,
                    width=416,
                    period=1728,
                    max_states=20000,
                    max_edges=200000,
                )
            except ValueError as error:
                assert "splits at a returning phase" in str(error)
            else:
                raise AssertionError("next cut was admitted without its extra guard")
            # Refusal must neither publish a partial projection nor retain scratch.
            baseline = (term.resource_ledger.nodes, term.resource_ledger.entries)
            try:
                term.prepare_joined_cut_415(max_edges=1)
            except ValueError as error:
                assert "edge budget" in str(error)
            else:
                raise AssertionError("insufficient graph budget was accepted")
            assert (
                term.resource_ledger.nodes,
                term.resource_ledger.entries,
            ) == baseline
            # The live owner must issue both ports without reacquiring its source.
            action = term.prepare_joined_cut_415()
            with patch(
                "number_compiler.sequences.double_reverse.reflected_boundary_return.close_reflected_boundary",
                side_effect=AssertionError("reopened checked boundary"),
            ):
                issued = action.read(9967)
                repeated = action.read(11695)
                assert issued.low_pair == repeated.low_pair
                assert issued.high_pair == repeated.high_pair
                assert repeated.width == issued.width + 864
                assert action.read(9967) == issued
                origin = action.read(9956)
                for target in (9956 + 576, 9956 + 864):
                    shifted = action.read(target)
                    assert (shifted.low_pair, shifted.high_pair, shifted.growth) != (
                        origin.low_pair,
                        origin.high_pair,
                        origin.growth,
                    )
                # The older equal-border alias is outside this source anchor.
                try:
                    action.read(9729)
                except ValueError as error:
                    assert "target" in str(error)
                else:
                    raise AssertionError("pre-anchor alias was admitted")
                action.read(11457)
                with patch.object(
                    DoubleReverseTemporalHashlife, "root_of", return_value=-1
                ):
                    try:
                        action.read(9967)
                    except ValueError as error:
                        assert "retired" in str(error)
                    else:
                        raise AssertionError("foreign root was accepted")
                try:
                    action.read(10**8)
                except ValueError as error:
                    assert "state-bit budget" in str(error)
                else:
                    raise AssertionError("physical width cap was bypassed")
            try:
                replace(action)
            except ValueError as error:
                assert "not issued" in str(error)
            else:
                raise AssertionError("forged action was accepted")
            original_labels: object = object.__getattribute__(action, "_labels")
            assert isinstance(original_labels, bytes)
            for forged in (
                bytes([original_labels[0] ^ 1]) + original_labels[1:],
                original_labels[:4]
                + bytes([original_labels[4] ^ 1])
                + original_labels[5:],
            ):
                object.__setattr__(action, "_labels", forged)
                try:
                    action.read(9967)
                except ValueError as error:
                    assert "binding changed" in str(error)
                else:
                    raise AssertionError("tampered response was accepted")
            object.__setattr__(action, "_labels", original_labels)
            object.__setattr__(action, "_width", 1)
            try:
                action.read(9967)
            except ValueError as error:
                assert "binding changed" in str(error)
            else:
                raise AssertionError("tampered width was accepted")
            # Cleanup must release the issued owner, not the altered field.
            object.__setattr__(action, "_owner", -1)
            action.close()
            try:
                action.read(9967)
            except ValueError as error:
                assert "closed" in str(error)
            else:
                raise AssertionError("closed action remained usable")
            phase = 9967 - 9956
            low = checked.suffixes[phase]
            nxt = checked.suffixes[phase + 1]
            growth = checked.physical_growth[phase]
            expected_head = tuple(
                nxt[i] // 2 + 5 * (nxt[i + 1] % 2) for i in (413, 414)
            )
            assert issued.width == len(literal) == 4983
            literal_low = tuple(int(digit) for digit in reversed(literal))
            assert issued.low_pair == (
                literal_low[414 - growth],
                literal_low[415 - growth],
            )
            assert issued.high_pair == (int(literal[413]), int(literal[414]))
            assert issued.growth == growth
            assert issued.position == 414
            assert issued.low_pair == (low[414 - growth], low[415 - growth])
            assert issued.high_pair == expected_head
            assert issued.low_incoming_carry == int(expected_head[0] >= 5)
            assert issued.high_incoming_carry == int(low[415 - growth] >= 5)
            assert issued.growth == growth
            assert (issued.checked_states, issued.checked_edges) == (13812, 138120)
            assert (
                term.resource_ledger.nodes,
                term.resource_ledger.entries,
            ) == baseline
        assert tuple(counters.get(key, 0) for key in counted) == before


if __name__ == "__main__":
    test_source()
