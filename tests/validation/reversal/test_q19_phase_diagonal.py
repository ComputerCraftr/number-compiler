"""Source-generated half-kick and diagonal guard cutover regressions."""

from __future__ import annotations

from importlib import import_module
from pathlib import Path
from random import Random
from types import ModuleType
from typing import Literal

import pytest

from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.reverse_add.admission.q19_border_control import (
    certify_border_growth,
)
from number_compiler.sequences.reverse_add.execution.q19_output import (
    ReversePairQ19OutputOwner,
)
from tests.support.installed_wheel_fixture import run_installed_wheel_fixture

pytestmark = pytest.mark.validation


def _reference_guard(interior: bytes, returns: int) -> int:
    """Enumerate both remote carries at each step of a short physical cut."""
    states = {interior}
    mask = 0
    for step in range(2 * returns):
        birth = step % 2 == 0
        next_states: set[bytes] = set()
        for source in states:
            carry = int(birth)
            low = bytearray()
            for coefficient in source:
                carry, digit = divmod(coefficient + carry, 10)
                low.append(digit)
            for incoming in (0, 1):
                high = bytearray()
                for coefficient in reversed(source):
                    incoming, digit = divmod(coefficient + incoming, 10)
                    high.append(digit)
                if birth:
                    high.append(7 + incoming)
                    del high[0]
                elif not incoming:
                    mask |= 1
                    continue
                next_states.add(
                    bytes(a + b for a, b in zip(low, reversed(high), strict=True))
                )
        states = next_states
    for source in states:
        mask |= 1 << (source[0] + 1)
    return mask


M = bytes((1, 4, 0, 5, 3, 7, 6, 4, 4, 1, 3, 2, 2, 3))
N = bytes((1, 4, 0, 5, 3, 7, 6, 8, 5, 5, 3, 2, 2, 3))


def _native() -> ModuleType:
    return import_module("number_compiler.kernels._reverse_quotients")


def _word(rng: Random, count: int) -> bytes:
    return b"".join(rng.choice((M, N)) for _ in range(count))


def _physical(interior: bytes) -> tuple[int, ...]:
    folded = bytes((17,)) + interior
    high = tuple(min(x, 9) for x in folded)
    low = tuple(x - y for x, y in zip(folded, high, strict=True))
    return low + high[::-1]


def _literal_ends(digits: tuple[int, ...]) -> tuple[int, int]:
    """Add decimal digits directly, with the real incoming carry at each end."""
    for _ in range(4):
        output: list[int] = []
        carry = 0
        for low, high in zip(digits, reversed(digits), strict=True):
            carry, emitted = divmod(low + high + carry, 10)
            output.append(emitted)
        if carry:
            output.append(carry)
        digits = tuple(output)
    return digits[-1], digits[0]


def _grammar(
    depth: int, first: bytes = M, copies: int = 1
) -> tuple[tuple[int, int, int], ...]:
    nodes: list[tuple[int, int, int]] = []

    def add(kind: int, a: int, b: int) -> int:
        nodes.append((kind, a, b))
        return len(nodes) - 1

    def word(w: bytes) -> int:
        q = add(0, w[0], 0)
        for s in w[1:]:
            q = add(1, q, add(0, s, 0))
        return q

    a, b = word(first), word(N)
    for _ in range(depth):
        a, b = add(1, a, b), add(1, b, a)
    add(2, a, copies)
    return tuple(nodes)


def test_diagonal_guard_matches_independent_oracle() -> None:
    q = _native()
    rng = Random(196)
    for i in range(400):
        interior = bytes(
            rng.randrange(19) if i % 2 else rng.choice((0, 9, 18))
            for _ in range(1 + i % 9)
        )
        h = 1 + i % 5
        assert q.guard98_profile(interior, h, True, 8192)[0] == _reference_guard(
            interior, h
        )


def test_fused_actions_preserve_continuation() -> None:
    q = _native()
    rng = Random(125)
    used = {"birth": 0, "diagonal": 0}

    def compare(src: bytes, h: int) -> None:
        fused = q.guard98_profile(src, h, True, 8192)
        assert fused[0] == q.guard98_profile(src, h, True, 8192, False)[0]
        used["birth"] += fused[3]["fused_births"]
        used["diagonal"] += fused[3]["fused_diagonals"]

    for i in range(5000):
        h = rng.randrange(1, 9)
        prefix = bytes(rng.randrange(19) for _ in range(rng.randrange(1, 10)))
        suffix = bytes(rng.randrange(19) for _ in range(rng.randrange(0, 10)))
        if i % 5 == 0:
            middle = bytes([rng.randrange(19)]) * rng.randrange(1, 150)
        elif i % 5 == 1:
            middle = _word(rng, rng.randrange(1, 10))
        elif i % 5 == 2:
            middle = bytes((18,)) + b"".join(
                rng.choice((bytes((9, 18, 0, 18)), bytes((0, 18, 9, 18))))
                for _ in range(rng.randrange(1, 20))
            )
        elif i % 5 == 3:
            middle = bytes(rng.randrange(19) for _ in range(rng.randrange(1, 60)))
        else:
            middle = bytes((8, 2, 2, 8)) + b"".join(
                rng.choice((bytes((2, 2, 8)), bytes((6, 8, 2, 2, 8))))
                for _ in range(rng.randrange(1, 20))
            )
        src = prefix + middle + suffix
        compare(src, h)
    # Ensure the planted branches are actually executed in the test.
    for src, h in (
        (bytes((4, 5, 18)) + bytes((9, 18, 0, 18)) * 20 + bytes((1, 0, 0, 0)), 9),
        (bytes((7,)) + M * 20 + bytes((1, 0, 0, 0)), 2),
    ):
        compare(src, h)
    assert all(used.values())


def test_overlapping_birth_and_diagonal_guard_preserves_each_face() -> None:
    q = _native()
    # Both certificates apply to this repeated pair. Check the full receiving
    # mask for each height, including the two-return boundary.
    program = ((0, 0, 0), (0, 1, 0), (1, 0, 1), (2, 2, 20))
    for height in range(1, 7):
        for prefix in (3, 4, 5, 8, 13, 18):
            for endpoint in (False, True):
                for remote in (0, 1, 9, 18):
                    suffix = bytes((remote, 0, 0, 0))
                    got = q.guard98_grammar(
                        bytes((prefix,)), program, suffix, height, endpoint, 8192
                    )
                    reference = q.guard98_profile(
                        bytes((prefix,)) + bytes((0, 1)) * 20 + suffix,
                        height,
                        endpoint,
                        8192,
                        False,
                    )
                    assert got[0] == reference[0]
                    if endpoint and height >= 2 and prefix == 4:
                        assert got[3]["fused_diagonals"] > 0


def test_aperiodic_delayed_eq_owner_cutover(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_Q19_PHASE_DIAGONAL", "1")
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_Q19_ONE_BIRTH_INGRESS", "1")
    q = _native()
    rng = Random(299)
    for a in (0, 1):
        for _ in range(20):
            src = bytes((7,)) + _word(rng, 100) + bytes((a, 0, 0, 0, 0))
            seed = _physical(src)
            end = _literal_ends(seed)
            assert end == ((9, 8) if a else (8, 8))
            mask, _, _, work = q.guard98_profile(src, 2, False, 8192)
            assert mask == (2 if a else 1) and work["fused_diagonals"] > 0
            if a:
                ledger = ResourceLedger()
                owner = ReversePairQ19OutputOwner(ledger, seed, base=10)
                try:
                    cert = certify_border_growth(
                        owner, owner.initial, steps=4, window_digits=2
                    )
                    cert.validate(owner, owner.initial)
                    assert cert.growth_word == (1, 0, 1, 0)
                    assert cert.outer_pairs[-1] == (9, 8)
                    assert not cert.full_integer_certified
                    assert (
                        ledger.counters["reverse_q19_native_guard_fused_diagonals"] > 0
                    )
                    assert cert.source_pair_inspections > 6
                finally:
                    owner.dispose()
                assert ledger.nodes == ledger.entries == 0


def test_canonical_receiving_rotations_and_huge_aperiodic_dag() -> None:
    q = _native()
    prefix = bytes((7,))
    suffix = bytes((1, 0, 0, 0, 0))
    for p in range(len(M)):
        motif = M[p:] + M[:p]
        got = q.guard98_grammar(prefix, _grammar(0, motif, 100), suffix, 2, True, 8192)
        assert (
            got[0]
            == q.guard98_profile(prefix + motif * 100 + suffix, 2, True, 8192, False)[0]
        )
    for a in (0, 1):
        suffix = bytes((a, 0, 0, 0, 0))
        for program in (_grammar(0, M, 10**12), _grammar(40)):
            mask, _, _, work = q.guard98_grammar(prefix, program, suffix, 2, True, 8192)
            assert mask == (1024 if a else 1)
            assert work["fused_diagonals"] > 0
            # A repeat builds at most two concatenations per exponent bit.
            assert (
                work["grammar_nodes"] <= len(program) + 2 * program[-1][2].bit_length()
            )
            assert work["grammar_appends"] > 0


def test_arbitrary_source_dag_and_refusals() -> None:
    q = _native()
    rng = Random(271)
    for _ in range(2000):
        words: list[bytes] = []
        nodes: list[tuple[int, int, int]] = []
        for j in range(1 + rng.randrange(20)):
            kind = rng.randrange(3) if words else 0
            if kind == 0:
                a = rng.randrange(19)
                b = 0
                word = bytes((a,))
            elif kind == 1:
                a = rng.randrange(j)
                b = rng.randrange(j)
                word = words[a] + words[b]
            else:
                a = rng.randrange(j)
                b = rng.randrange(5)
                word = words[a] * b
            if len(word) > 5000:
                kind = 0
                a = rng.randrange(19)
                b = 0
                word = bytes((a,))
            words.append(word)
            nodes.append((kind, a, b))
        prefix = bytes(rng.randrange(19) for _ in range(1 + rng.randrange(5)))
        suffix = bytes(rng.randrange(19) for _ in range(rng.randrange(5)))
        h = 1 + rng.randrange(8)
        assert (
            q.guard98_grammar(prefix, tuple(nodes), suffix, h, True, 8192)[0]
            == q.guard98_profile(prefix + words[-1] + suffix, h, True, 8192, False)[0]
        )
    with pytest.raises(ValueError, match="child"):
        q.guard98_grammar(bytes((7,)), ((1, 0, 0),), b"", 2, True, 8192)
    with pytest.raises(ValueError, match="budget"):
        q.guard98_grammar(bytes((7,)), _grammar(40), b"", 2, True, 1)
    with pytest.raises(ValueError, match="overflow"):
        q.guard98_grammar(bytes((7,)), ((0, 4, 0), (2, 0, 2**63)), b"", 2, True, 8192)


def test_initial_owner_consumes_compressed_pair_root(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_Q19_PHASE_DIAGONAL", "1")
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_Q19_ONE_BIRTH_INGRESS", "1")
    _native()
    # The decisive remote endpoint is beyond the raw-cut state budget.
    # The actual owner's initial root compresses the repeated source.
    digits = _physical(bytes((7,)) + M * 1000 + bytes((1, 0, 0, 0, 0)))
    ledger = ResourceLedger()
    owner = ReversePairQ19OutputOwner(ledger, digits, base=10)
    try:
        assert len(digits) // 2 > 8192 and len(owner.arena.nodes) * 4 < len(digits) // 2
        cert = certify_border_growth(
            owner, owner.initial, steps=4, window_digits=2, max_states=8192
        )
        cert.validate(owner, owner.initial)
        assert cert.growth_word == (1, 0, 1, 0) and cert.outer_pairs[-1] == (9, 8)
        assert not cert.full_integer_certified
        assert cert.max_visited_states <= 8192 and cert.source_pair_inspections <= 8192
        assert ledger.counters["reverse_q19_native_guard_grammar_export_work"] > 0
        assert ledger.counters["reverse_q19_native_guard_grammar_nodes"] > 0
        assert ledger.counters["reverse_q19_native_guard_fused_diagonals"] > 0
        cached = certify_border_growth(
            owner, owner.initial, steps=4, window_digits=2, max_states=8192
        )
        assert cached is cert
    finally:
        owner.dispose()
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("mode", ("native", "pure"))
def test_installed_diagonal_event(mode: Literal["native", "pure"]) -> None:
    run_installed_wheel_fixture(
        Path(__file__).with_name("q19_phase_event_fixture.py"), mode
    )
