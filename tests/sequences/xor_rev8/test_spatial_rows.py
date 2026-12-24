"""Exercise the same spatial rows on finite and compressed octal sources."""

from __future__ import annotations

from typing import Never

import pytest

from number_compiler import NumberCompiler, Xor2Rev8TermQuery, Xor3Rev8TermQuery
from number_compiler.arithmetic.automata.ledgered_slp import LedgerSLPArena
from number_compiler.arithmetic.automata.slp_walks import iter_symbols
from number_compiler.arithmetic.carry.octal_spatial_action import OctalSpatialAction
from number_compiler.arithmetic.contracts.input_validation import is_object_tuple
from number_compiler.resources.ledger import OwnedMemo, ResourceLedger
from number_compiler.sequences.xor_rev8.spatial_rows import (
    SpatialOctalWord,
    advance_spatial_word,
)
from number_compiler.sequences.xor_rev8.term import XorRev8Term
from tests.sequences.xor_rev8.literal import xor_oct_step

_LOW = "701234567"
_MOTIF = "76525243"
_HIGH = "525217257"


@pytest.mark.parametrize("multiplier", (2, 3, 93))
def test_eight_compressed_physical_rows_preserve_both_charts(
    multiplier: int,
) -> None:
    copies = 1 << 128
    ledger = ResourceLedger()
    scratch = ledger.register("octal-test-spatial-scratch", "temporary_work")
    arena = LedgerSLPArena(ledger, "octal-test", "test")
    action = OctalSpatialAction(arena, multiplier)
    root = arena.concat_many(
        (
            arena.word(tuple(map(int, _LOW))),
            arena.repeat(arena.word(tuple(map(int, _MOTIF))), copies),
            arena.word(tuple(map(int, _HIGH))),
        )
    )
    short_copies = 64
    short = int((_LOW + _MOTIF * short_copies + _HIGH)[::-1], 8)
    extra_width = (copies - short_copies) * len(_MOTIF)
    try:
        for _ in range(8):
            root = advance_spatial_word(arena, action, root, scratch)
            short = xor_oct_step(short, multiplier)
            reference = format(short, "o")[::-1]
            spatial = SpatialOctalWord(arena, action, root, scratch)
            width = arena.nodes[root].length
            assert width == len(reference) + extra_width
            assert spatial.band(0, 40) == tuple(map(int, reference[:40]))
            assert spatial.band(width - 40, 40) == tuple(map(int, reference[-40:]))
            assert spatial.band((1 << 96) + 160, 24) == tuple(
                map(int, reference[160:184])
            )
        assert ledger.counters["xor_rev8_spatial_paired_columns"] < 2048
    finally:
        action.dispose()
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0


def _check_reflected_bands(
    query_type: type[Xor2Rev8TermQuery] | type[Xor3Rev8TermQuery],
    multiplier: int,
) -> dict[str, int]:
    seed = int((_LOW + _MOTIF * 96 + _HIGH)[::-1], 8)
    value = seed
    for _ in range(8):
        value = xor_oct_step(value, multiplier)
    reference = format(value, "o")[::-1]

    term = NumberCompiler(shared_cache=False).project(query_type(8, seed=seed))
    assert term.read_digit_band(212, 24) == tuple(map(int, reference[212:236]))
    assert term.read_digit_band(215, 15) == tuple(map(int, reference[215:230]))
    metrics = term.execution_metrics()
    assert metrics is not None
    work = dict(metrics.construction.xor_rev8_work or ())
    assert work["spatial_physical_rows"] == 8
    assert work["spatial_paired_columns"] < len(reference)
    assert work["spatial_band_digits"] == 39
    return work


@pytest.mark.parametrize(
    ("query_type", "multiplier"), ((Xor2Rev8TermQuery, 2), (Xor3Rev8TermQuery, 3))
)
def test_public_cut_reuses_spatial_rows_without_an_integer_endpoint(
    query_type: type[Xor2Rev8TermQuery] | type[Xor3Rev8TermQuery],
    multiplier: int,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden(*args: object, **kwargs: object) -> Never:
        pytest.fail("octal spatial cut built a whole integer endpoint")

    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_XOR_REV8_SPATIAL", "1")
    monkeypatch.setattr(XorRev8Term, "_literal", forbidden)
    monkeypatch.setattr(SpatialOctalWord, "value", forbidden)
    work = _check_reflected_bands(query_type, multiplier)
    assert work["spatial_retained_child_joins"] > 0


def test_spatial_carry_memo_is_bound_to_its_multiplier() -> None:
    ledger = ResourceLedger()
    arena = LedgerSLPArena(ledger, "octal-binding-test", "test")
    action = OctalSpatialAction(arena, 2)
    try:
        root = arena.word((7, 12))
        exact = action.apply(root)
        action.multiplier = 3
        with pytest.raises(RuntimeError, match="lost its source binding"):
            action.apply(root)
        action.multiplier = 2
        assert action.apply(root) == exact
    finally:
        action.dispose()
        arena.dispose()


@pytest.mark.parametrize("multiplier", (2, 3))
def test_physical_action_hit_skips_reflection_and_keeps_successor(
    multiplier: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    import number_compiler.sequences.xor_rev8.spatial_rows as spatial_rows

    ledger = ResourceLedger()
    scratch = ledger.register("octal-physical-hit-scratch", "temporary_work")
    arena = LedgerSLPArena(ledger, "octal-physical-hit", "test")
    action = OctalSpatialAction(arena, multiplier)
    roots = [arena.word(tuple(map(int, text[::-1]))) for text in ("1060", "1270")]
    try:
        expected = [
            advance_spatial_word(arena, action, root, scratch) for root in roots
        ]
        for successor, source in zip(expected, ("1060", "1270"), strict=True):
            assert "".join(map(str, arena.materialize(successor)))[::-1] == format(
                xor_oct_step(int(source, 8), multiplier), "o"
            )

        def forbidden(*args: object, **kwargs: object) -> Never:
            pytest.fail("physical action reopened its paired source")

        monkeypatch.setattr(spatial_rows, "pair_reflected_word", forbidden)
        for root, successor in zip(roots, expected, strict=True):
            assert advance_spatial_word(arena, action, root, scratch) == successor
        assert ledger.counters["xor_rev8_spatial_physical_action_hits"] == 2
        monkeypatch.undo()
        changed = arena.word(tuple(map(int, "1370"[::-1])))
        result = advance_spatial_word(arena, action, changed, scratch)
        assert "".join(map(str, arena.materialize(result)))[::-1] == format(
            xor_oct_step(int("1370", 8), multiplier), "o"
        )
        assert ledger.counters["xor_rev8_spatial_physical_action_hits"] == 2
        action.multiplier = 5 - multiplier
        with pytest.raises(RuntimeError, match="lost its source binding"):
            advance_spatial_word(arena, action, roots[0], scratch)
    finally:
        action.dispose()
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("multiplier", (2, 3))
def test_physical_parent_joins_retained_ordered_child_actions(
    multiplier: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    import number_compiler.arithmetic.carry.octal_spatial_action as octal_actions
    from number_compiler.sequences.xor_rev8.reflected_grammar import pair_reflected_word

    ledger = ResourceLedger()
    scratch = ledger.register("octal-parent-join-scratch", "temporary_work")
    arena = LedgerSLPArena(ledger, "octal-parent-join", "test")
    action = OctalSpatialAction(arena, multiplier)
    source = "1060"
    root = arena.word(tuple(map(int, source[::-1])))
    try:
        pairs = pair_reflected_word(arena, root, scratch)
        parent = arena.nodes[pairs]
        assert parent.kind == "CONCAT"
        action.apply(parent.left)
        action.apply(parent.right)
        leaf_work = ledger.counters["xor_rev8_spatial_leaf_actions"]

        def forbidden(*args: object, **kwargs: object) -> Never:
            pytest.fail("retained child actions were scheduled again")

        with monkeypatch.context() as patch:
            patch.setattr(octal_actions, "_schedule_children", forbidden)
            successor = advance_spatial_word(arena, action, root, scratch)
        assert "".join(map(str, arena.materialize(successor)))[::-1] == format(
            xor_oct_step(int(source, 8), multiplier), "o"
        )
        assert ledger.counters["xor_rev8_spatial_retained_child_joins"] == 1
        assert ledger.counters["xor_rev8_spatial_leaf_actions"] == leaf_work
        assert advance_spatial_word(arena, action, root, scratch) == successor
        assert ledger.counters["xor_rev8_spatial_physical_action_hits"] == 1
    finally:
        action.dispose()
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize(
    ("query_type", "multiplier", "motif", "copies"),
    ((Xor2Rev8TermQuery, 2, "52", 256), (Xor3Rev8TermQuery, 3, "6512", 150)),
)
def test_spatial_source_reuses_its_zero_successor(
    query_type: type[Xor2Rev8TermQuery] | type[Xor3Rev8TermQuery],
    multiplier: int,
    motif: str,
    copies: int,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_XOR_REV8_SPATIAL", "1")
    seed = int(motif * copies, 8)
    value = seed
    for _ in range(8):
        value = xor_oct_step(value, multiplier)
    term = NumberCompiler(shared_cache=False).project(query_type(8, seed=seed))
    assert term.read_digit_band(0, 8) == tuple((value >> (3 * i)) & 7 for i in range(8))
    metrics = term.execution_metrics()
    assert metrics is not None
    work = dict(metrics.construction.xor_rev8_work or ())
    assert work["spatial_physical_rows"] == 8
    assert work["spatial_physical_action_hits"] == 6
    if multiplier == 3:
        assert work["width_zero_hits"] == 1


def test_bounded_spatial_action_does_not_retain_optional_physical_receipt() -> None:
    ledger = ResourceLedger(max_nodes=10_000)
    scratch = ledger.register("octal-physical-budget-scratch", "temporary_work")
    arena = LedgerSLPArena(ledger, "octal-physical-budget", "test")
    action = OctalSpatialAction(arena, 3)
    try:
        root = arena.word((0, 6, 0, 1))
        expected = advance_spatial_word(arena, action, root, scratch)
        assert advance_spatial_word(arena, action, root, scratch) == expected
        assert ledger.counters.get("xor_rev8_spatial_physical_action_hits", 0) == 0
    finally:
        action.dispose()
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0


def test_physical_action_eviction_and_stale_source() -> None:
    ledger = ResourceLedger()
    scratch = ledger.register("octal-physical-eviction-scratch", "temporary_work")
    arena = LedgerSLPArena(ledger, "octal-physical-eviction", "test")
    action = OctalSpatialAction(arena, 3)
    try:
        roots = [
            arena.word(tuple(map(int, text[::-1]))) for text in ("1060", "1270", "1370")
        ]
        expected = [
            advance_spatial_word(arena, action, root, scratch) for root in roots
        ]
        assert advance_spatial_word(arena, action, roots[0], scratch) == expected[0]
        assert ledger.counters.get("xor_rev8_spatial_physical_action_hits", 0) == 0
        assert advance_spatial_word(arena, action, roots[0], scratch) == expected[0]
        assert ledger.counters["xor_rev8_spatial_physical_action_hits"] == 1

        boundary = len(arena.nodes)
        arena.word((7, 7, 7, 6))
        assert len(arena.nodes) > boundary
        arena.rollback_unpublished_suffix(boundary)
        with pytest.raises(RuntimeError, match="lost its source binding"):
            advance_spatial_word(arena, action, roots[0], scratch)
    finally:
        action.dispose()
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("after_deletion", (False, True))
def test_physical_action_eviction_recovers_after_store_failure(
    after_deletion: bool, monkeypatch: pytest.MonkeyPatch
) -> None:
    ledger = ResourceLedger()
    scratch = ledger.register("octal-physical-fault-scratch", "temporary_work")
    arena = LedgerSLPArena(ledger, "octal-physical-fault", "test")
    action = OctalSpatialAction(arena, 3)
    roots = [
        arena.word(tuple(map(int, text[::-1]))) for text in ("1060", "1270", "1370")
    ]
    original = OwnedMemo[object, object].__delitem__

    def broken_delete(self: OwnedMemo[object, object], key: object) -> None:
        if after_deletion:
            original(self, key)
        raise RuntimeError("injected deletion failure")

    try:
        for root in roots[:2]:
            advance_spatial_word(arena, action, root, scratch)
        with monkeypatch.context() as fault:
            fault.setattr(OwnedMemo, "__delitem__", broken_delete)
            with pytest.raises(RuntimeError, match="injected deletion failure"):
                advance_spatial_word(arena, action, roots[2], scratch)
        result = advance_spatial_word(arena, action, roots[2], scratch)
        assert "".join(map(str, arena.materialize(result)))[::-1] == format(
            xor_oct_step(int("1370", 8), 3), "o"
        )
        assert advance_spatial_word(arena, action, roots[2], scratch) == result
    finally:
        action.dispose()
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("after_publication", (False, True))
def test_physical_action_publication_recovers_after_store_failure(
    after_publication: bool, monkeypatch: pytest.MonkeyPatch
) -> None:
    ledger = ResourceLedger()
    scratch = ledger.register("octal-physical-publish-scratch", "temporary_work")
    arena = LedgerSLPArena(ledger, "octal-physical-publish", "test")
    action = OctalSpatialAction(arena, 3)
    root = arena.word(tuple(map(int, "1060"[::-1])))
    original = OwnedMemo[object, object].__setitem__

    def broken_publication(
        self: OwnedMemo[object, object], key: object, value: object
    ) -> None:
        if not is_object_tuple(key) or len(key) != 1:
            original(self, key, value)
            return
        if after_publication:
            original(self, key, value)
        raise RuntimeError("injected publication failure")

    try:
        with monkeypatch.context() as fault:
            fault.setattr(OwnedMemo, "__setitem__", broken_publication)
            with pytest.raises(RuntimeError, match="injected publication failure"):
                advance_spatial_word(arena, action, root, scratch)
        result = advance_spatial_word(arena, action, root, scratch)
        assert "".join(map(str, arena.materialize(result)))[::-1] == format(
            xor_oct_step(int("1060", 8), 3), "o"
        )
        assert advance_spatial_word(arena, action, root, scratch) == result
    finally:
        action.dispose()
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize(
    ("multiplier", "start", "first", "second"),
    (
        (2, "1060", "462", "132"),
        (2, "1270", "432", "42"),
        (3, "1013", "10310", None),
        (3, "1023", "10620", None),
    ),
)
def test_width_birth_and_zero_trim_keep_physical_reflection_origin(
    multiplier: int, start: str, first: str, second: str | None
) -> None:
    ledger = ResourceLedger()
    scratch = ledger.register("octal-trim-test", "temporary_work")
    arena = LedgerSLPArena(ledger, "octal-trim-test", "test")
    action = OctalSpatialAction(arena, multiplier)
    try:
        root = arena.word(tuple(map(int, start[::-1])))
        root = advance_spatial_word(arena, action, root, scratch)
        assert "".join(map(str, arena.materialize(root)))[::-1] == first
        root = advance_spatial_word(arena, action, root, scratch)
        expected = format(xor_oct_step(int(first, 8), multiplier), "o")
        assert "".join(map(str, arena.materialize(root)))[::-1] == expected
        if second is not None:
            assert expected == second
    finally:
        action.dispose()
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("multiplier", (2, 3))
def test_constant_pair_action_contracts_before_opening_child(
    multiplier: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    ledger = ResourceLedger()
    arena = LedgerSLPArena(ledger, "octal-constant-test", "test")
    action = OctalSpatialAction(arena, multiplier)
    try:
        length = 10**120
        root = arena.repeat(arena.terminal(8 * 3 + 0), length)

        def forbidden(*args: object, **kwargs: object) -> Never:
            pytest.fail("constant action opened its child")

        monkeypatch.setattr(action, "_terminal", forbidden)
        for inlet in range(multiplier):
            result = action.apply(root, (inlet,))
            assert result.carry == (0,)
            assert arena.nodes[result.root].length == length
            assert result.extent == length
            assert arena.nodes[result.root].kind in ("CONCAT", "REPEAT")
        assert ledger.counters["xor_rev8_spatial_constant_run_actions"] == 1
        assert (
            ledger.counters["xor_rev8_spatial_constant_run_carry_evaluations"]
            <= 4 * multiplier
        )
        assert ledger.counters.get("xor_rev8_spatial_leaf_actions", 0) == 0
    finally:
        action.dispose()
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize(
    ("query_type", "multiplier"), ((Xor2Rev8TermQuery, 2), (Xor3Rev8TermQuery, 3))
)
def test_native_interval_fold_before_paired_grammar(
    query_type: type[Xor2Rev8TermQuery] | type[Xor3Rev8TermQuery],
    multiplier: int,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    import number_compiler.arithmetic.carry.octal_spatial_action as actions
    import number_compiler.sequences.xor_rev8.spatial_rows as spatial_rows

    def oracle(
        x: int, y: int, width: int, mode: int
    ) -> tuple[tuple[int, int, int], ...]:
        mask = (1 << (3 * width)) - 1
        rows: list[tuple[int, int, int]] = []
        for carry in range(mode):
            product = mode * y + carry
            digits = (x ^ product) & mask
            rows.append(
                (digits, product >> (3 * width), (digits.bit_length() + 2) // 3)
            )
        return tuple(rows)

    def forbidden(*_args: object, **_kwargs: object) -> Never:
        pytest.fail("paired grammar was constructed before native interval folding")

    monkeypatch.setattr(actions, "octal_word_kernel", lambda: oracle)
    monkeypatch.setenv("NUMBER_COMPILER_REV8_WORD_RAM", "1")
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_XOR_REV8_SPATIAL", "1")
    monkeypatch.setattr(spatial_rows, "pair_reflected_word", forbidden)
    work = _check_reflected_bands(query_type, multiplier)
    assert work["spatial_word_actions"] > 0


def test_interval_native_invalid_receipt_refuses(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    import number_compiler.arithmetic.carry.octal_spatial_action as actions

    monkeypatch.setenv("NUMBER_COMPILER_REV8_WORD_RAM", "1")

    def malformed(
        x: int, y: int, width: int, mode: int
    ) -> tuple[tuple[int, int, int], ...]:
        return ((0, 0, 9),) * 2

    monkeypatch.setattr(actions, "octal_word_kernel", lambda: malformed)
    ledger = ResourceLedger()
    scratch = ledger.register("invalid-native-scratch", "temporary_work")
    arena = LedgerSLPArena(ledger, "invalid-native", "test")
    action = OctalSpatialAction(arena, 2)
    root = arena.word(tuple([1, 2, 3, 4] * 8))
    try:
        with pytest.raises(RuntimeError, match="invalid native octal action row"):
            advance_spatial_word(arena, action, root, scratch)
    finally:
        action.dispose()
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0


@pytest.mark.parametrize("width", (128, 256, 512))
def test_spatial_band_visits_skewed_row_once(
    width: int, monkeypatch: pytest.MonkeyPatch
) -> None:
    from collections.abc import Generator

    from number_compiler.sequences.xor_rev8 import spatial_rows

    ledger = ResourceLedger()
    scratch = ledger.register("octal-band-test", "temporary_work")
    arena = LedgerSLPArena(ledger, "octal-test", "test")
    action = OctalSpatialAction(arena, 3)
    symbols = tuple(i % 7 + 1 for i in range(width))
    root = arena.empty()
    for digit in symbols:
        root = arena.concat(root, arena.terminal(digit))
    tasks = 0

    def count_task(_node: bool) -> None:
        nonlocal tasks
        tasks += 1

    def measured(
        source: LedgerSLPArena,
        node: int,
        *,
        begin: int,
        end: int,
        ledger: ResourceLedger,
        owner: int,
    ) -> Generator[int, None, None]:
        return iter_symbols(
            source,
            node,
            begin=begin,
            end=end,
            ledger=ledger,
            owner=owner,
            on_task=count_task,
        )

    monkeypatch.setattr(spatial_rows, "iter_symbols", measured)
    try:
        word = SpatialOctalWord(arena, action, root, scratch)
        assert word.band(0, width + 3) == (*symbols, 0, 0, 0)
        assert tasks == 2 * width - 1
        assert word.band(width + 10**30, 2) == (0, 0)
        assert tasks == 2 * width - 1
        assert word.band(width - 2, 4) == (*symbols[-2:], 0, 0)
        assert tasks == 2 * width + 3
    finally:
        action.dispose()
        arena.dispose()
    assert ledger.nodes == ledger.entries == 0
