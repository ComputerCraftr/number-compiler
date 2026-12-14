"""Installed event search must use a real guard and preserve first-hit order."""

from __future__ import annotations

import contextlib
import io
import json
import os
import sys
from unittest.mock import patch

from number_compiler.api import (
    FirstPalindromeQuery,
    NumberCompiler,
    ReverseAddTermQuery,
)
from number_compiler.api.cli import main
from number_compiler.sequences.reverse_add.execution import q19_event_spans
from number_compiler.sequences.reverse_add.execution.power import ReverseAddPoweredTerm


def literal(seed: int) -> int | None:
    for offset in range(1, 5):
        text = str(seed)
        seed += int(text[::-1])
        if str(seed) == str(seed)[::-1]:
            return offset
    return None


def check_event(seed: int) -> None:
    expected = literal(seed)
    args = [
        "reverse-add",
        "--seed",
        str(seed),
        "--first-palindrome-within",
        "4",
        "--format",
        "json",
    ]
    with contextlib.redirect_stdout(io.StringIO()) as stream:
        assert main(args, shared_cache=False) == 0
    assert json.loads(stream.getvalue())["info"]["first-palindrome-within"] == {
        "first_generation": expected,
        "searched_through": expected or 4,
    }
    query = FirstPalindromeQuery(ReverseAddTermQuery(0, seed=seed), 4)
    assert NumberCompiler(shared_cache=False).first_palindrome(query) == expected


native = sys.argv[1] == "native"
os.environ["NUMBER_COMPILER_ENABLE_Q19_PHASE_DIAGONAL"] = "1"
os.environ.pop("NUMBER_COMPILER_ENABLE_Q19_ONE_BIRTH_INGRESS", None)
os.environ.pop("NUMBER_COMPILER_ENABLE_Q19_EDGE_CHECKPOINT", None)
motifs = ("14053764413223", "14053768553223")
body = "".join(motifs[i.bit_count() % 2] for i in range(64))
for marker in ("1", "0"):
    high = "97" + body + marker + "0000"
    value = int(high + "0" * (len(high) - 1) + "8")
    admitted = native and marker == "1"
    with patch.object(
        q19_event_spans,
        "search_physical_prefix",
        wraps=q19_event_spans.search_physical_prefix,
    ) as fallback:
        if admitted:
            fallback.side_effect = AssertionError(
                "guarded mismatch reopened physical rows"
            )
        check_event(value)
        if admitted:
            term = ReverseAddPoweredTerm(value, 0, base=10)
            assert term.first_palindrome_within(4) is None
            work = dict(term.resource_ledger.counters)
            assert work["reverse_q19_native_guard_fused_diagonals"] > 0
            assert work["reverse_q19_native_guard_contracted_columns"] > 0
            assert term.first_palindrome_within(4) is None
            assert (
                term.resource_ledger.counters["reverse_q19_native_guard_source_reads"]
                == work["reverse_q19_native_guard_source_reads"]
            )
        else:
            assert fallback.called

# A symmetric outer pair alone does not prove a palindrome.
for seed in (98, 908, 9118, 928, 29, 196, 90008):
    check_event(seed)
