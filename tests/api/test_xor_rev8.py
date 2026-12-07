"""Public values, digit demands, and budget boundaries for octal XOR."""

from __future__ import annotations

from typing import Never

import pytest

from number_compiler import NumberCompiler, Xor2Rev8TermQuery, Xor3Rev8TermQuery
from number_compiler.api.cli import main
from number_compiler.api.reverse_payloads import XorRev8TermPayload
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.sequences.xor_rev8.term import XorRev8Term
from tests.support.private_attributes import private_test_attribute


def literal(seed: int, multiplier: int, ticks: int) -> int:
    for _ in range(ticks):
        seed ^= multiplier * int(format(seed, "o")[::-1], 8)
    return seed


@pytest.mark.parametrize(
    ("query_type", "multiplier", "seed", "symbolic"),
    (
        (Xor2Rev8TermQuery, 2, 1, True),
        (Xor2Rev8TermQuery, 2, 3, True),
        (Xor2Rev8TermQuery, 2, 0o140, False),
        (Xor3Rev8TermQuery, 3, 1, True),
        (Xor3Rev8TermQuery, 3, 0o1210100000, True),
        (Xor3Rev8TermQuery, 3, 3, False),
        (Xor3Rev8TermQuery, 3, 0o1100, False),
    ),
)
def test_public_order_and_fallback(
    query_type: type[Xor2Rev8TermQuery] | type[Xor3Rev8TermQuery],
    multiplier: int,
    seed: int,
    symbolic: bool,
) -> None:
    ticks = 33
    compiler = NumberCompiler(shared_cache=False)
    term = compiler.project(query_type(ticks, seed=seed))
    expected = literal(seed, multiplier, ticks)
    order = format(expected, "o")[::-1].ljust(42, "0")
    assert term.read_digit_band(2, 40) == tuple(map(int, order[2:42]))
    assert term.digit(9) == int(order[9])
    assert term.materialize() == expected
    metrics = term.execution_metrics()
    assert metrics is not None
    work = dict(metrics.construction.xor_rev8_work or ())
    if symbolic:
        assert "literal_steps" not in work
    else:
        assert work["literal_steps"] == ticks
        assert work["literal_endpoints"] == 1


def test_huge_bands_avoid_literal_and_rendering(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden(*args: object, **kwargs: object) -> Never:
        pytest.fail("indexed digit demand entered a physical row or endpoint")

    monkeypatch.setattr(XorRev8Term, "_literal", forbidden)
    monkeypatch.setattr(XorRev8Term, "materialize", forbidden)
    n = 10**100
    compiler = NumberCompiler(shared_cache=False)
    two = compiler.project(Xor2Rev8TermQuery(n, seed=1, max_fallback_steps=0))
    three = compiler.project(Xor3Rev8TermQuery(n, seed=1, max_fallback_steps=0))
    assert two.digit(0) == 5
    assert two.read_digit_band(n - 2, 4) == (1, 0, 0, 0)
    assert three.read_digit_band(0, 5) == (3, 0, 0, 0, 0)
    assert three.read_digit_band((n - 1) // 2, 4) == (1, 0, 0, 0)


def test_budget_and_initial_values() -> None:
    compiler = NumberCompiler()
    for seed in (0, 0o700):
        assert compiler.project(Xor2Rev8TermQuery(0, seed=seed)).materialize() == seed
    zero = compiler.project(Xor3Rev8TermQuery(10**100, seed=0, max_fallback_steps=0))
    assert zero.read_digit_band(10**80, 2) == (0, 0)
    with pytest.raises(BlockContextBudgetExceeded, match="max-fallback-steps"):
        compiler.project(Xor3Rev8TermQuery(11, seed=3, max_fallback_steps=10)).digit(0)
    with pytest.raises(BlockContextBudgetExceeded, match="seed exceeds"):
        compiler.project(Xor3Rev8TermQuery(0, seed=8, max_state_bits=3))
    with pytest.raises(BlockContextBudgetExceeded, match="intermediate state"):
        compiler.project(Xor3Rev8TermQuery(1, seed=3, max_state_bits=3)).digit(0)
    huge = compiler.project(Xor2Rev8TermQuery(10**100, seed=1))
    with pytest.raises(ValueError, match="max-output-bits"):
        huge.materialize(max_bits=16)
    with pytest.raises(ValueError, match="band width"):
        huge.read_digit_band(0, 4097)


@pytest.mark.parametrize("query_type", (Xor2Rev8TermQuery, Xor3Rev8TermQuery))
def test_literal_band_clips_large_source_and_preserves_padding(
    query_type: type[Xor2Rev8TermQuery] | type[Xor3Rev8TermQuery],
) -> None:
    source = "71402536" * 750
    expected = tuple(map(int, reversed(source)))
    query = query_type(0, seed=int(source, 8), max_state_bits=3 * len(source))
    projected = NumberCompiler(shared_cache=False).project(query)
    for start, count in ((0, 31), (1000, 4096), (len(source) - 5, 16)):
        assert projected.read_digit_band(start, count) == (
            expected[start : start + count] + (0,) * max(0, start + count - len(source))
        )
    assert projected.read_digit_band(10**80, 2) == (0, 0)
    with pytest.raises(BlockContextBudgetExceeded):
        NumberCompiler(max_context_nodes=61, shared_cache=False).project(
            query
        ).read_digit_band(0, 31)


def test_sparse_contact_value_and_receipt_binding() -> None:
    seed = int("1000600001000000000001001" + "0" * 120, 8)
    # The final two ones are too close for the contact source. The bounded
    # route must retain its exact value even when the attempt is refused.
    compiler = NumberCompiler(shared_cache=False)
    fallback = compiler.project(Xor3Rev8TermQuery(40, seed=seed))
    assert fallback.materialize() == literal(seed, 3, 40)
    refused = compiler.project(Xor3Rev8TermQuery(40, seed=seed, max_fallback_steps=0))
    with pytest.raises(BlockContextBudgetExceeded, match="max-fallback-steps"):
        refused.digit(0)

    seed = int("1000600001" + "0" * 15 + "1" + "0" * 120, 8)
    expected = literal(seed, 3, 39)
    term = compiler.project(Xor3Rev8TermQuery(39, seed=seed, max_fallback_steps=0))
    assert term.materialize() == expected
    assert isinstance(term.payload, XorRev8TermPayload)
    receipt = private_test_attribute(term.payload.term, "_issued")
    assert receipt is not None
    width = (seed.bit_length() + 2) // 3
    object.__setattr__(receipt, "width", width + 1)
    try:
        with pytest.raises(ValueError, match="receipt binding changed"):
            term.read_digit_band(0, 4)
    finally:
        object.__setattr__(receipt, "width", width)


@pytest.mark.parametrize("radius", (2, 8, 32))
def test_xor3_equal_edges_do_not_determine_width_or_second_units(radius: int) -> None:
    high, low = "1" * radius, "52" * (radius // 2)
    reset_zero = int(f"{high}0{low}", 8)
    reset_two = int(f"{high}7{low}", 8)
    next_zero = literal(reset_zero, 3, 1)
    next_two = literal(reset_two, 3, 1)
    assert len(format(next_zero, "o")) == 2 * radius + 1
    assert len(format(next_two, "o")) == 2 * radius + 2
    assert next_zero % 8 == next_two % 8
    compiler = NumberCompiler(shared_cache=False)
    for seed, expected in ((reset_zero, 3), (reset_two, 2)):
        assert literal(seed, 3, 2) % 8 == expected
        assert compiler.project(Xor3Rev8TermQuery(2, seed=seed)).digit(0) == expected


def test_xor3_dense_seed_needs_new_leading_port_after_shrink() -> None:
    compiler = NumberCompiler(shared_cache=False)
    for index, leading in ((820, 1), (822, 5)):
        source = literal(3, 3, index)
        word = format(source, "o")
        product = 3 * int(word[::-1], 8)
        assert (len(word), word[0], word[-1]) == (481, "1", "0")
        assert product >> (3 * len(word)) == 0
        assert len(format(source ^ product, "o")) == 480
        result = compiler.project(Xor3Rev8TermQuery(index + 1, seed=3))
        assert result.read_digit_band(479, 2) == (leading, 0)


def test_receipt_mutation_and_cartier_dispatch() -> None:
    compiler = NumberCompiler(shared_cache=False)
    for ticks in (64, 65):
        term = compiler.project(Xor2Rev8TermQuery(ticks, seed=1, max_fallback_steps=0))
        expected = format(literal(1, 2, ticks), "o")[::-1][:8]
        assert term.read_digit_band(0, 8) == tuple(map(int, expected))
        metrics = term.execution_metrics()
        assert metrics is not None
        work = dict(metrics.construction.xor_rev8_work or ())
        assert ("cartier_compiled_sections" in work) == (ticks == 65)
    term = compiler.project(Xor3Rev8TermQuery(30, seed=1, max_fallback_steps=0))
    assert term.digit(0) == 3 and isinstance(term.payload, XorRev8TermPayload)
    receipt = private_test_attribute(term.payload.term, "_issued")
    assert receipt is not None
    object.__setattr__(receipt, "seed", 3)
    try:
        with pytest.raises(ValueError, match="receipt binding changed"):
            term.read_digit_band(1, 4)
    finally:
        object.__setattr__(receipt, "seed", 1)


@pytest.mark.parametrize(
    ("extra", "reason"),
    (
        (("--spatial-band-count", "4097"), "--spatial-band-count"),
        (("--spatial-band-start", "-1"), "--spatial-band-start"),
        (("--spatial-band-start", "255", "--max-index-bits", "7"), "--max-index-bits"),
        (("--spatial-band-count", "4", "--max-output-bits", "8"), "--max-output-bits"),
    ),
)
def test_cli_rejects_bad_band_before_source(
    extra: tuple[str, ...],
    reason: str,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    def forbidden(*args: object, **kwargs: object) -> Never:
        pytest.fail("invalid band issued a source")

    monkeypatch.setattr(NumberCompiler, "project", forbidden)
    assert (
        main(
            [
                "xor3rev8",
                "--seed",
                "1",
                "--nth",
                "6",
                "--no-value",
                "--info",
                "spatial.digit-band",
                *extra,
            ]
        )
        == 2
    )
    assert reason in capsys.readouterr().err


def test_guarded_padded_pair_reads_without_physical_rows(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_XOR2_PADDED_PAIR", "1")
    seed = int("41307" + "0" * 25, 8)
    ticks = 47
    expected = literal(seed, 2, ticks)
    term = NumberCompiler(shared_cache=False).project(
        Xor2Rev8TermQuery(ticks, seed=seed, max_fallback_steps=0)
    )
    assert term.read_digit_band(0, 32) == tuple(
        (expected >> (3 * i)) & 7 for i in range(32)
    )
    assert term.materialize(max_bits=100) == expected
    metrics = term.execution_metrics()
    assert metrics is not None
    work = dict(metrics.construction.xor_rev8_work or ())
    assert work["padded_pair_band_digits"] >= 32
    assert work["padded_pair_endpoints"] == 1
    assert "cartier_endpoints" not in work
    assert "literal_steps" not in work


def test_guarded_padded_pair_refuses_bad_head(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_XOR2_PADDED_PAIR", "1")
    seed = int("7531246350605" + "0" * 22, 8)
    term = NumberCompiler(shared_cache=False).project(
        Xor2Rev8TermQuery(32, seed=seed, max_fallback_steps=0)
    )
    with pytest.raises(BlockContextBudgetExceeded, match="max-fallback-steps"):
        term.digit(0)


@pytest.mark.parametrize(
    ("head", "expected_width_change"), (("20", 1), ("521", -2), ("520", None))
)
def test_padded_pair_issues_two_step_normalized_successor_before_replay(
    head: str, expected_width_change: int | None, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_XOR2_PADDED_PAIR", "1")
    seed = int(head + "0" * 24, 8)
    value = literal(seed, 2, 44)

    def forbidden(*args: object, **kwargs: object) -> Never:
        pytest.fail("padded source opened a literal physical row")

    monkeypatch.setattr(XorRev8Term, "_literal", forbidden)
    projected = NumberCompiler(shared_cache=False).project(
        Xor2Rev8TermQuery(44, seed=seed, max_fallback_steps=0)
    )
    expected = format(value, "o")[::-1]
    assert projected.read_digit_band(0, 40) == tuple(
        map(int, expected.ljust(40, "0")[:40])
    )
    assert projected.materialize(max_bits=256) == value
    metrics = projected.execution_metrics()
    assert metrics is not None
    work = dict(metrics.construction.xor_rev8_work or ())
    assert work["padded_entry_admissions"] == 1
    occupied = len(head.rstrip("0"))
    assert work["padded_entry_rotor_columns"] == occupied + 1
    assert work["padded_pair_source_digits"] == occupied
    assert "literal_steps" not in work
    result = literal(seed, 2, 2)
    if expected_width_change is None:
        assert result == 0
    else:
        assert (
            len(format(result, "o")) == len(format(seed, "o")) + expected_width_change
        )


def test_padded_entry_refuses_unclosed_and_over_budget_successors(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_XOR2_PADDED_PAIR", "1")
    # The second row of this source has a head outside the closed rotor.
    unclosed = int("7531246350605" + "0" * 22, 8)
    request = Xor2Rev8TermQuery(32, seed=unclosed, max_fallback_steps=32)
    projected = NumberCompiler(shared_cache=False).project(request)
    assert projected.materialize(max_bits=512) == literal(unclosed, 2, 32)
    metrics = projected.execution_metrics()
    assert metrics is not None
    work = dict(metrics.construction.xor_rev8_work or ())
    assert work["literal_steps"] == 32
    assert "padded_entry_admissions" not in work

    # Source 20 gains one physical column after the second tick. The padded
    # issuer must respect the original bit cap before any later shortcut.
    grows = int("20" + "0" * 24, 8)
    tight = Xor2Rev8TermQuery(
        32, seed=grows, max_fallback_steps=0, max_state_bits=grows.bit_length()
    )
    with pytest.raises(BlockContextBudgetExceeded, match="fallback-steps"):
        NumberCompiler(shared_cache=False).project(tight).read_digit_band(0, 2)


def test_padded_entry_revalidates_successor_width_before_reuse(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.xor_rev8.padded_pair import PaddedEntrySource

    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_XOR2_PADDED_PAIR", "1")
    seed = int("20" + "0" * 24, 8)
    projection = NumberCompiler(shared_cache=False).project(
        Xor2Rev8TermQuery(44, seed=seed, max_fallback_steps=0)
    )
    projection.read_digit_band(0, 2)
    assert isinstance(projection.payload, XorRev8TermPayload)
    receipt: object = object.__getattribute__(projection.payload.term, "_issued")
    assert isinstance(receipt, PaddedEntrySource)
    successor = receipt.successor
    assert successor is not None
    width = successor.width
    object.__setattr__(successor, "width", width + 1)
    try:
        with pytest.raises(ValueError, match="receipt binding changed"):
            projection.read_digit_band(0, 2)
    finally:
        object.__setattr__(successor, "width", width)


@pytest.mark.parametrize("limit", ("scratch", "publication"))
def test_padded_entry_reservation_refusal_releases_work(
    monkeypatch: pytest.MonkeyPatch, limit: str
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_XOR2_PADDED_PAIR", "1")
    seed = int("521" + "0" * 24, 8)
    width = (seed.bit_length() + 2) // 3
    compiler = (
        NumberCompiler(max_context_nodes=width + 8, shared_cache=False)
        if limit == "scratch"
        else NumberCompiler(max_cache_entries=0, shared_cache=False)
    )
    projected = compiler.project(Xor2Rev8TermQuery(44, seed=seed, max_fallback_steps=0))
    with pytest.raises(BlockContextBudgetExceeded, match="fallback-steps"):
        projected.read_digit_band(0, 2)
    assert isinstance(projected.payload, XorRev8TermPayload)
    ledger = projected.payload.term.resource_ledger
    assert ledger.counters.get("xor_rev8_padded_entry_admissions", 0) == 0
    assert ledger.nodes == ledger.entries == 0
    assert not any(row.accounting_delta for row in ledger.inventory())


def test_padded_entry_huge_zero_gap_keeps_trimmed_source_binding(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_XOR2_PADDED_PAIR", "1")
    padding = 100_000
    seed = int("521" + "0" * padding, 8)
    index = 10**80
    # The source-owned successor uses the checked six-tick pair rotor.
    expected = literal(seed, 2, 4 + (index - 4) % 6)
    expected_width = (expected.bit_length() + 2) // 3
    query = Xor2Rev8TermQuery(
        index, seed=seed, max_fallback_steps=0, max_state_bits=3 * (padding + 4)
    )
    projection = NumberCompiler(shared_cache=False).project(query)
    for start in (0, expected_width - 16):
        assert projection.read_digit_band(start, 16) == tuple(
            (expected >> (3 * i)) & 7 for i in range(start, start + 16)
        )
    metrics = projection.execution_metrics()
    assert metrics is not None
    work = dict(metrics.construction.xor_rev8_work or ())
    assert work["padded_entry_admissions"] == 1
    assert work["padded_pair_source_digits"] == 3
    assert work["padded_entry_rotor_columns"] == 4
    assert "literal_steps" not in work


def test_padded_entry_counter_failure_rolls_back_publication(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_XOR2_PADDED_PAIR", "1")
    seed = int("521" + "0" * 24, 8)
    projection = NumberCompiler(shared_cache=False).project(
        Xor2Rev8TermQuery(44, seed=seed, max_fallback_steps=0)
    )
    assert isinstance(projection.payload, XorRev8TermPayload)
    term = projection.payload.term
    ledger = term.resource_ledger
    original = ledger.bump

    def failed(name: str, value: int = 1) -> None:
        if name == "xor_rev8_padded_entry_admissions":
            raise RuntimeError("interrupted admission")
        original(name, value)

    monkeypatch.setattr(ledger, "bump", failed)
    with pytest.raises(RuntimeError, match="interrupted admission"):
        projection.read_digit_band(0, 2)
    assert ledger.nodes == ledger.entries == 0
    monkeypatch.setattr(ledger, "bump", original)
    assert projection.read_digit_band(0, 2) == tuple(
        (literal(seed, 2, 44) >> (3 * i)) & 7 for i in range(2)
    )
