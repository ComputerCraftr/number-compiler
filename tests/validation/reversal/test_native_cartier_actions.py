"""Native spatial banks honor complete source seams and accounting."""

from __future__ import annotations

import sys
from pathlib import Path

import pytest

from number_compiler.arithmetic.carry.native_reverse_actions import (
    diagonal_endpoint,
)
from number_compiler.arithmetic.carry.rev10_macro_receipt import (
    record_macro_work,
)
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.resources.metric_keys import native_reverse as keys


@pytest.mark.parametrize("multiplier", (2, 5))
@pytest.mark.parametrize("center", ("7", "8"))
def test_native_source_action_matches_literal_with_exact_seams(
    multiplier: int, center: str, monkeypatch: pytest.MonkeyPatch
) -> None:
    native = pytest.importorskip("number_compiler.kernels._reverse_quotients")
    for name in (
        "NUMBER_COMPILER_ENABLE_NATIVE_REVERSE",
        "NUMBER_COMPILER_ENABLE_REV10_DENSE",
        "NUMBER_COMPILER_REV10_MACRO",
        "NUMBER_COMPILER_REV10_CARTIER",
    ):
        monkeypatch.setenv(name, "1")
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_REV10_FRONT", "0")
    previous = sys.get_int_max_str_digits()
    sys.set_int_max_str_digits(0)
    try:
        source = "4158" * 600 + center + "5148" * 600
        expected = int(source)
        for _ in range(1024):
            expected = multiplier * int(str(expected)[::-1])
        actual, _, receipt = native.multiply_macro_profiled(source, multiplier, 1024, 3)
        assert actual == str(expected)
        assert receipt[13] > 0 and receipt[14] > 0 and receipt[15] > 0
        ledger = ResourceLedger()
        owner = ledger.register("native-source-action", "scratch")
        try:
            result = diagonal_endpoint(
                ledger,
                owner,
                int(source),
                multiplier,
                1024,
                22000,
                lambda digits, _work: digits,
            )
            assert result == actual
            assert ledger.counters[keys.NATIVE_CARTIER_REGIONS] > 0
            assert ledger.counters[keys.NATIVE_MACRO_BANDS] > 0
        finally:
            ledger.mark_disposed(owner)
        assert ledger.nodes == ledger.entries == 0
    finally:
        sys.set_int_max_str_digits(previous)


def test_native_work_receipt_rejects_incoherent_or_unbounded_work() -> None:
    ledger = ResourceLedger()
    for receipt in ((0,) * 11 + (1, 0, 0, 0, 0, 0), (1,) * 17):
        with pytest.raises(RuntimeError, match="native macro"):
            record_macro_work(ledger, receipt, 0)


def test_native_reflected_consumer_uses_source_checked_port(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    pytest.importorskip("number_compiler.kernels._reflected_multiply")
    from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
    from number_compiler.sequences.double_reverse.temporal_carry_spacetime import (
        try_native_reflected_endpoint,
    )

    for name in (
        "NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY",
        "NUMBER_COMPILER_ENABLE_REV10_DENSE",
        "NUMBER_COMPILER_REV10_MACRO",
        "NUMBER_COMPILER_REV10_CARTIER",
    ):
        monkeypatch.setenv(name, "1")
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_REV10_FRONT", "0")
    previous = sys.get_int_max_str_digits()
    sys.set_int_max_str_digits(0)
    ledger = ResourceLedger()
    scratch = ledger.register("native-reflected", "scratch")
    arena = LedgerSLPArena(ledger, "native-reflected", "source")
    try:
        root = arena.concat_many(
            (
                arena.word((1, 7)),
                arena.repeat(arena.word((4, 1, 5, 8)), 1024),
                arena.word((8, 8)),
            )
        )
        expected = int("17" + "4158" * 1024 + "88")
        for _ in range(1024):
            expected = 2 * int(str(expected)[::-1])
        result = try_native_reflected_endpoint(arena, root, 512, 0, scratch)
        assert result is not None
        assert "".join(map(str, arena.materialize(result))) == str(expected)
        assert ledger.counters[keys.NATIVE_CARTIER_REGIONS] == 1
    finally:
        arena.dispose()
        ledger.mark_disposed(scratch)
        sys.set_int_max_str_digits(previous)
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("multiplier", (2, 5))
def test_nonclosing_source_uses_exact_native_fallback(
    multiplier: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    native = pytest.importorskip("number_compiler.kernels._reverse_quotients")
    for name in (
        "NUMBER_COMPILER_ENABLE_REV10_DENSE",
        "NUMBER_COMPILER_REV10_MACRO",
        "NUMBER_COMPILER_REV10_CARTIER",
    ):
        monkeypatch.setenv(name, "1")
    previous = sys.get_int_max_str_digits()
    sys.set_int_max_str_digits(0)
    try:
        source = "1234567890" * 512 + "1"
        actual, _, receipt = native.multiply_macro_profiled(source, multiplier, 1024, 3)
        assert receipt[11] > 0 and receipt[13] == 0
        expected = int(source)
        for _ in range(1024):
            expected = multiplier * int(str(expected)[::-1])
        assert actual == str(expected)
    finally:
        sys.set_int_max_str_digits(previous)


def test_native_and_python_periodic_identity_share_phase_contract(
    tmp_path: Path,
) -> None:
    """Check the executing native chart and Python owner on the same words."""
    import os
    import random
    import shutil
    import subprocess

    from number_compiler.arithmetic.automata.cyclic_word_power import canonical_ring

    compiler = shutil.which(os.environ.get("CXX", "c++"))
    if compiler is None:
        pytest.skip("requires a C++20 compiler")
    header = (
        Path(__file__).resolve().parents[3]
        / "src/number_compiler/kernels/native_reverse"
    )
    source = tmp_path / "periodic_identity.cpp"
    executable = tmp_path / "periodic_identity"
    source.write_text(
        '#include "cartier_lie_ring.hpp"\n'
        "#include <iostream>\n"
        "#include <string>\n"
        "int main() {\n"
        "  std::string word;\n"
        "  while (std::cin >> word) {\n"
        "    auto result = rev10::cartier::canonical(word);\n"
        "    std::cout << result.word << ' ' << result.phase << '\\n';\n"
        "  }\n"
        "}\n"
    )
    subprocess.run(
        [compiler, "-std=c++20", "-I", str(header), str(source), "-o", str(executable)],
        check=True,
        capture_output=True,
        timeout=60,
    )
    rng = random.Random(421)
    words = ["7", "222", "41584158", "31313", "808080", "121121"]
    words.extend(
        "".join(str(rng.randrange(10)) for _ in range(rng.randrange(1, 33)))
        for _ in range(256)
    )
    process = subprocess.run(
        [str(executable)],
        input="\n".join(words) + "\n",
        text=True,
        check=True,
        capture_output=True,
        timeout=60,
    )
    output = process.stdout.splitlines()
    assert len(output) == len(words)
    for word, row in zip(words, output, strict=True):
        native_word, native_phase = row.split()
        original = tuple(map(int, word))
        period = next(
            width
            for width in range(1, len(word) + 1)
            if len(word) % width == 0
            and all(word[index] == word[index % width] for index in range(len(word)))
        )
        primitive = word[:period]
        expected = min(primitive[i:] + primitive[:i] for i in range(period))
        assert native_word == expected
        canonical, entry = canonical_ring(original)
        assert native_word == "".join(map(str, canonical))
        assert int(native_phase) == entry
        for phase in range(period):
            _, pointed = canonical_ring(original, phase)
            assert pointed == (entry + phase) % period


@pytest.mark.parametrize("multiplier", (2, 5))
def test_marked_cartier_receiving_context(
    multiplier: int,
) -> None:
    pytest.importorskip("number_compiler.kernels._reverse_quotients")
    from number_compiler.arithmetic.carry.native_reverse_actions import (
        guarded_cartier_band,
    )

    previous = sys.get_int_max_str_digits()
    sys.set_int_max_str_digits(0)
    ledger = ResourceLedger()
    owner = ledger.register("marked-cartier-receiver", "scratch")
    try:
        source = "4158" * 600 + "7" + "5148" * 600
        value = int(source)
        point, pairs = 2100, 512
        m, radix = multiplier, 10 // multiplier
        # Independent two-sheet raw chart control. Only the protected
        # period-four source is needed; the native receiving owner checks
        # its actual containment in the full original source separately.
        word = tuple(map(int, source[::-1][:4]))
        marks: list[tuple[int, int, int, int]] = []
        for _ in range(pairs + 1):
            y = tuple(
                m * (word[i] % radix) + word[(i + 1) % 4] // radix for i in range(4)
            )
            i = point % 4
            p = m * (y[(i - 1) % 4] // radix) + word[i] // radix
            q = m * (y[i] // radix) + word[(i + 1) % 4] // radix
            z = tuple(m * (y[j] % radix) + y[(j - 1) % 4] // radix for j in range(4))
            marks.append((word[i], p, q, z[i]))
            word = z[-1:] + z[:-1]
        n = m * m
        # Exact JOINT masks, not product of digit and carry marginals.
        for denied in {None, marks[0], marks[1], marks[7]}:
            mask = bytearray([1]) * (10 * n * n)
            if denied is not None:
                d, p, q, _ = denied
                mask[(d * n + p) * n + q] = 0
            expected = next(
                (i + 1 for i, mark in enumerate(marks[:-1]) if mark == denied), None
            )
            result = guarded_cartier_band(
                ledger, owner, value, m, pairs, point, bytes(mask)
            )
            assert result is not None
            assert (result.digit, result.left, result.right, result.emitted) == marks[
                -1
            ]
            assert result.first_possible == result.first_unavoidable == expected
        assert (
            guarded_cartier_band(
                ledger, owner, value, m, pairs, 10, bytes([1]) * (10 * n * n)
            )
            is None
        )
    finally:
        ledger.mark_disposed(owner)
        sys.set_int_max_str_digits(previous)
    assert ledger.nodes == ledger.entries == 0


def test_marked_cartier_rejects_pair_integer_overflow() -> None:
    native = pytest.importorskip("number_compiler.kernels._reverse_quotients")
    allowed = bytes([1]) * 160
    with pytest.raises(OverflowError):
        native.guarded_cartier_band("4158" * 64, 2, 1 << 64, 100, allowed)
    with pytest.raises(ValueError):
        native.guarded_cartier_band("4158" * 64, 2, -1, 100, allowed)
