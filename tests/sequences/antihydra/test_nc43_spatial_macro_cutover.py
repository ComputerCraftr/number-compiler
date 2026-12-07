"""Independent exact arithmetic and forbidden dispatch gates for NC43 macro cells."""

from __future__ import annotations

from collections.abc import Callable
from random import Random
from typing import Literal

import pytest

from number_compiler.arithmetic.automata import carry_spacetime_trace as traces
from number_compiler.arithmetic.automata import ordered_spatial_band as bands
from number_compiler.arithmetic.contracts.input_validation import (
    is_exact_integer_tuple,
    object_mapping,
    require_integer,
)
from number_compiler.arithmetic.fields import ordered_matrix as matrices
from number_compiler.resources.ledger import ResourceLedger
from number_compiler.sequences.antihydra.mahler_pow5_ordered_blocks import (
    Pow5OrderedBlock,
    Pow5OrderedBlockSource,
)
from tests.support.private_attributes import (
    private_test_attribute,
    set_private_test_attribute,
)


def _source_integer(
    source: Pow5OrderedBlockSource, name: Literal["_exponent", "_width", "_value"]
) -> int:
    return require_integer(private_test_attribute(source, name), name, 0)


def _source_trace(source: Pow5OrderedBlockSource) -> traces.Pow5SpatialTrace:
    trace = private_test_attribute(source, "_spatial_trace")
    assert isinstance(trace, traces.Pow5SpatialTrace)
    return trace


def _macro(source: Pow5OrderedBlockSource) -> bands.OrderedSpatialBand | None:
    action = private_test_attribute(source, "_macro")
    assert action is None or isinstance(action, bands.OrderedSpatialBand)
    return action


def _band_key(value: object) -> bands.BandKey:
    assert is_exact_integer_tuple(value) and len(value) == 4
    inlet, width, below, span = value
    return inlet, width, below, span


def _raw_keys(trace: traces.Pow5SpatialTrace) -> tuple[bands.BandKey, ...]:
    memo = object_mapping(private_test_attribute(trace, "_memo"))
    assert memo is not None
    return tuple(_band_key(key) for key in memo)


def _action_key(raw: bands.BandKey) -> bands.BandKey:
    key = private_test_attribute(bands, "_action_key")
    assert callable(key)
    return _band_key(key(raw))


def _ignore_charge(*_values: int) -> None:
    pass


def _packed(value: int) -> int:
    return sum(int(digit) << (24 * i) for i, digit in enumerate(str(value)[::-1]))


def _literal(word: str) -> matrices.Matrix2:
    a, b, c, d = 1, 0, 0, 1
    for digit in word:
        x = int(digit) + 1
        a, b, c, d = a * x + b, a, c * x + d, c
    return matrices.Matrix2((a, b, c, d))


def _check(response: bands.OrderedSpatialBand, source: int, span: int) -> None:
    word = "".join(str(source * 5**t) for t in range(1, span + 1))
    assert response.product == _literal(word)
    assert response.endpoint == _packed(source * 5**span)
    assert response.widths == tuple(len(str(source * 5**t)) for t in range(1, span + 1))
    rng = Random(source)
    for _ in range(12):
        begin = rng.randrange(len(word) + 1)
        end = rng.randrange(begin, len(word) + 1)
        assert response.segment(begin, end - begin) == _literal(word[begin:end])


def test_ordered_macro_composition_and_significant_widths() -> None:
    rng = Random(43530)
    for width in range(1, 33):
        previous = None
        for span in range(1, 5):
            for _ in range(3):
                source = rng.randrange(10 ** (width - 1), 10**width)
                result = bands.compile_ordered_spatial_band(
                    _packed(source), width, span, previous
                )
                _check(result, source, span)
                previous = result
    _check(bands.compile_ordered_spatial_band(0, 1, 4, None), 0, 4)


def test_complete_ordered_band_hit_forbids_terminal_and_join(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    source = 12345678901234567890123456789012
    prior = bands.compile_ordered_spatial_band(_packed(source), 32, 4, None)
    assert prior.root.children is not None
    assert prior.root.children[0].children is not None

    def forbidden(*_args: object, **_kwargs: object) -> None:
        pytest.fail("completed macro was reconstructed")

    with monkeypatch.context() as guard:
        guard.setattr(traces, "trace_leaf", forbidden)
        guard.setattr(bands, "_fold", forbidden)
        guard.setattr(bands, "_join", forbidden)
        same = bands.compile_ordered_spatial_band(_packed(source), 32, 4, prior)
        assert same is prior
        assert same.product == prior.product
    _check(same, source, 4)


def test_nonterminal_child_hit_under_changed_parent(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    source = 12345678901234567890123456789012
    following = source + 10**31
    prior = bands.compile_ordered_spatial_band(_packed(source), 32, 4, None)
    assert prior.root.children is not None
    lower = prior.root.children[0]
    assert lower.children is not None
    protected = {child.key for child in lower.children}
    leaf = traces.trace_leaf
    join = private_test_attribute(bands, "_join")
    assert callable(join)
    hits: list[bands.BandKey] = []

    def checked_leaf(inlet: int, width: int, below: int, span: int) -> tuple[int, ...]:
        key = inlet, width, below, span
        assert key not in protected, "child leaf dispatched on a whole macro hit"
        return leaf(*key)

    def checked_join(
        key: bands.BandKey, low: bands.SpatialBand, high: bands.SpatialBand
    ) -> bands.SpatialBand:
        assert key != lower.key, "complete nonterminal child reconstructed"
        hits.append(key)
        result: object = join(key, low, high)
        assert isinstance(result, bands.SpatialBand)
        return result

    monkeypatch.setattr(traces, "trace_leaf", checked_leaf)
    monkeypatch.setattr(bands, "_join", checked_join)
    response = bands.compile_ordered_spatial_band(_packed(following), 32, 4, prior)
    assert response.root.children is not None and response.root.children[0] is lower
    assert hits
    _check(response, following, 4)


def test_raw_trace_retains_whole_nonterminal_for_promotion(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    source = 12345678901234567890123456789012
    following = source + 10**31
    ledger = ResourceLedger()
    with traces.Pow5SpatialTrace(ledger, ordered_cache=True) as trace:
        trace.issue(_packed(source), 32, 4)
        retained = {key for key in _raw_keys(trace) if key[1] > 16}
        assert len(retained) == 1
        assert trace.has_ordered_hit(_packed(following), 32, 4, None)
        original = traces.trace_leaf
        protected = next(iter(retained))
        # The retained lower parent must be promoted, not recursively opened.
        protected_inlet, length, _, span = protected
        half = length // 2
        low_key = (protected_inlet & ((1 << (24 * half)) - 1), half, 0, span)

        def checked(inlet: int, width: int, below: int, span: int) -> tuple[int, ...]:
            key = inlet, width, below, span
            assert key != low_key, "promoted nonterminal reopened a leaf"
            return original(*key)

        monkeypatch.setattr(traces, "trace_leaf", checked)
        response = trace.issue_ordered(_packed(following), 32, 4, None)
        assert _action_key(protected) in dict(response.cache)
        _check(response, following, 4)
    assert ledger.nodes == ledger.entries == 0


def test_live_source_promotes_before_physical_dispatch(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_SPATIAL_MACRO", "1")
    ledger = ResourceLedger(max_nodes=10000)
    with Pow5OrderedBlockSource(ledger, spatial=True) as source:
        while _source_integer(source, "_exponent") < 8:
            source.next_block(1, 100)
        assert private_test_attribute(source, "_spatial_value") is True
        # Warm a completed response at the exact authenticated physical inlet.
        assert _source_integer(source, "_value") == _packed(5**8)
        _source_trace(source).issue(
            _source_integer(source, "_value"), _source_integer(source, "_width"), 4
        )
        before = private_test_attribute(source, "_block")
        trace = _source_trace(source)
        probe = trace.has_ordered_hit
        probe_calls = 0

        def tracked_probe(
            source24: int,
            width: int,
            span: int,
            previous: bands.OrderedSpatialBand | None,
        ) -> bool:
            nonlocal probe_calls
            probe_calls += 1
            return probe(source24, width, span, previous)

        def forbidden(*_args: object, **_kwargs: object) -> None:
            pytest.fail("live source dispatched an already completed physical tile")

        with monkeypatch.context() as guard:
            guard.setattr(trace, "has_ordered_hit", tracked_probe)
            guard.setattr(traces, "trace_leaf", forbidden)
            guard.setattr(traces.Pow5SpatialTrace, "issue", forbidden)
            guard.setattr(Pow5OrderedBlockSource, "_geometric_rows", forbidden)
            block = source.next_block(4, 100)
            assert probe_calls == 1
            word = "".join(str(5**t) for t in range(9, 13))
            assert block.product == _literal(word)
            assert (
                _macro(source) is not None
                and private_test_attribute(source, "_word") is None
            )
            assert _source_integer(source, "_value") == _packed(5**12)
            for i in range(len(word) + 1):
                assert block.prefix(i) == _literal(word[:i])
            assert isinstance(before, Pow5OrderedBlock)
            with pytest.raises(ValueError, match="stale"):
                _ = before.product
        next_block = source.next_block(1, 100)
        assert next_block.product == _literal(str(5**13))
    assert ledger.nodes == ledger.entries == 0


def test_macro_promotion_refusal_preserves_exact_terminal(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_SPATIAL_MACRO", "1")
    # The original raw trace owns 22 entries; no extra candidate entries fit.
    ledger = ResourceLedger(max_nodes=10000, max_cache_entries=22)
    with Pow5OrderedBlockSource(ledger, spatial=True) as source:
        while _source_integer(source, "_exponent") < 8:
            source.next_block(1, 100)
        _source_trace(source).issue(
            _source_integer(source, "_value"), _source_integer(source, "_width"), 4
        )
        block = source.next_block(4, 100)
        assert _macro(source) is None
        assert block.product == _literal("".join(str(5**t) for t in range(9, 13)))
    assert ledger.nodes == ledger.entries == 0


def test_completed_parent_is_probed_before_reopening_dyadic_children(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    rng = Random(435)
    a, b, c = (rng.getrandbits(128) for _ in range(3))
    b -= (a + b) % 5
    q = a | (b << 128) | (a << 256) | (c << 384)
    count = 512
    key = (q % (5 << 128), 128)
    assert ((q >> 256) % (5 << 128), 128) == key
    calls: list[tuple[int, int]] = []
    period = matrices.dyadic_band_period

    def checked(value: int, rows: int, width: int, odd: int) -> int:
        calls.append((value, rows))
        return period(value, rows, width, odd)

    monkeypatch.setattr(matrices, "dyadic_band_period", checked)
    got = matrices.compile_dyadic_ordered_band(
        q, count, 1, _ignore_charge, use_memo=True, reuse_completed=True
    )
    assert got == _literal("".join(str((q >> i) % 10) for i in range(count)))
    assert calls.count(key) == 1


def test_repeated_eight_row_admission_precedes_wordram_table(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.arithmetic.fields import dyadic_eight_rows

    def forbidden(*_args: object, **_kwargs: object) -> None:
        pytest.fail("fixed Word-RAM table opened despite exact periodic admission")

    monkeypatch.setattr(dyadic_eight_rows, "eight_row_interval", forbidden)
    assert matrices.compile_dyadic_ordered_band(
        0, 8, 1, _ignore_charge, use_memo=True
    ) == _literal("0" * 8)


def test_raw_macro_binding_refuses_mutated_memo() -> None:
    ledger = ResourceLedger()
    source = 12345678901234567890123456789012
    with traces.Pow5SpatialTrace(ledger, ordered_cache=True) as trace:
        trace.issue(_packed(source), 32, 4)
        key = _raw_keys(trace)[0]
        memo = private_test_attribute(trace, "_memo")
        overwrite = private_test_attribute(memo, "__setitem__")
        assert callable(overwrite)
        overwrite(key, (0,) * 4)
        set_private_test_attribute(trace, "_key", None)
        with pytest.raises(ValueError, match="macro binding"):
            trace.issue_ordered(_packed(source), 32, 4, None)
    assert ledger.nodes == ledger.entries == 0


def test_macro_publication_replaces_the_prior_word_binding(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_SPATIAL_MACRO", "1")
    ledger = ResourceLedger(max_nodes=10000)
    with Pow5OrderedBlockSource(ledger, spatial=True) as source:
        while _source_integer(source, "_exponent") < 9:
            source.next_block(1, 100)
        assert private_test_attribute(source, "_word_binding") is not None
        value, width, exponent = (
            _source_integer(source, "_value"),
            _source_integer(source, "_width"),
            _source_integer(source, "_exponent"),
        )
        _source_trace(source).issue(value, width, 4)
        block = source.next_block(4, 100)
        assert (
            _macro(source) is not None
            and private_test_attribute(source, "_word_binding") is None
        )
        assert block.product == _literal(
            "".join(str(5**t) for t in range(exponent + 1, exponent + 5))
        )
    assert ledger.nodes == ledger.entries == 0


def test_different_lower_carry_seams_do_not_alias() -> None:
    left = 12345678901234567890123456789012
    right = left + 1
    first = bands.compile_ordered_spatial_band(_packed(left), 32, 4, None)
    second = bands.compile_ordered_spatial_band(_packed(right), 32, 4, first)
    assert first.root.key != second.root.key
    assert first.product != second.product
    _check(first, left, 4)
    _check(second, right, 4)


def test_macro_binding_rejects_recycled_ids_and_changed_children(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from number_compiler.sequences.antihydra import (
        mahler_pow5_ordered_blocks as ordered_blocks,
    )

    # Simulate recycled object addresses throughout publication and lookup.
    def recycled_id(_value: object) -> int:
        return 1

    monkeypatch.setattr(ordered_blocks, "id", recycled_id, raising=False)
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_SPATIAL_MACRO", "1")
    ledger = ResourceLedger(max_nodes=100000)
    with Pow5OrderedBlockSource(ledger, spatial=True) as source:
        while _source_integer(source, "_exponent") < 20:
            source.next_block(1, 100)
        inlet, width = (
            _source_integer(source, "_value"),
            _source_integer(source, "_width"),
        )
        _source_trace(source).issue(inlet, width, 4)
        block = source.next_block(4, 100)
        macro = _macro(source)
        assert macro is not None
        root = macro.root
        independent = bands.compile_ordered_spatial_band(inlet, width, 4, None)
        children = independent.root.children
        assert children is not None
        changed = root._replace(children=(children[1], children[0]))
        set_private_test_attribute(source, "_macro", macro._replace(root=changed))
        with pytest.raises(ValueError, match="macro source binding changed"):
            block.segment(1, 2)
    assert ledger.nodes == ledger.entries == 0


def test_ordered_macro_builds_each_complete_leaf_key_once(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.delenv("NUMBER_COMPILER_ENABLE_CF_CONTINUANT", raising=False)
    source = 11111111111111111111111111111111
    seen: set[tuple[int, ...]] = set()
    leaf = traces.trace_leaf

    def checked(inlet: int, width: int, below: int, span: int) -> tuple[int, ...]:
        key = inlet, width, below, span
        assert key not in seen
        seen.add(key)
        return leaf(*key)

    monkeypatch.setattr(traces, "trace_leaf", checked)
    response = bands.compile_ordered_spatial_band(_packed(source), 32, 4, None)
    assert seen
    _check(response, source, 4)


def test_fused_spatial_leaf_matches_literal_and_whole_hit(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The complete action wins before native dispatch; carries affect misses."""
    from number_compiler.kernels import native_continuant_module

    native = getattr(native_continuant_module(), "spatial_ordered_tile", None)
    if not callable(native):
        # Wheels without the optional extension retain the exact Python path.
        monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_CONTINUANT", "1")
        _check(
            bands.compile_ordered_spatial_band(_packed(123456789), 9, 4, None),
            123456789,
            4,
        )
        return
    run_native: Callable[..., object] = native
    calls: list[tuple[object, ...]] = []

    class Module:
        @staticmethod
        def spatial_ordered_tile(*args: object) -> object:
            calls.append(args)
            return run_native(*args)

    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_CONTINUANT", "1")
    monkeypatch.setattr(bands, "native_continuant_module", Module)
    rng = Random(43017)
    for width in (1, 8, 16, 17, 32):
        for span in range(1, 5):
            source = rng.randrange(10 ** (width - 1), 10**width)
            previous = bands.compile_ordered_spatial_band(
                _packed(source), width, span, None
            )
            _check(previous, source, span)
            before = len(calls)
            assert (
                bands.compile_ordered_spatial_band(
                    _packed(source), width, span, previous
                )
                is previous
            )
            assert len(calls) == before
    assert calls


def test_lower_halo_quotient_preserves_each_incoming_carry() -> None:
    # Exhaustive causal halos up to four digits, not only the final row.
    for span in range(1, 5):
        for below in range(span + 1):
            observed: dict[int, tuple[int, ...]] = {}
            for lower in range(10**below):
                packed = sum(
                    int(d) << (24 * i)
                    for i, d in enumerate(f"{lower:0{below}d}"[::-1][:below])
                )
                action = _action_key((packed, 1, below, span))
                carries = tuple(
                    (5**tick * lower) // 10**below for tick in range(1, span + 1)
                )
                assert observed.setdefault(action[2], carries) == carries


def test_wide_ordered_band_carry_and_exact_fallback() -> None:
    previous = None
    for width in (33, 47, 64):
        value = int("1" + "09" * ((width - 1) // 2) + ("0" if width % 2 == 0 else ""))
        assert len(str(value)) == width
        response = bands.compile_ordered_spatial_band(
            _packed(value), width, 4, previous
        )
        _check(response, value, 4)
        previous = response
    with pytest.raises(ValueError, match="width"):
        bands.compile_ordered_spatial_band(_packed(10**64), 65, 4, None)


def test_live_wide_macro_successor_uses_authenticated_packed_source(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_SPATIAL_MACRO", "1")
    ledger = ResourceLedger(max_nodes=1_000_000)
    with Pow5OrderedBlockSource(ledger, spatial=True) as source:
        while _source_integer(source, "_width") < 32:
            source.next_block(1, 200)
        assert private_test_attribute(source, "_spatial_value") is True
        _source_trace(source).issue(
            _source_integer(source, "_value"), _source_integer(source, "_width"), 4
        )
        source.next_block(4, 1000)
        assert (
            _source_integer(source, "_width") == 35
            and _source_integer(source, "_exponent") == 49
        )
        assert _macro(source) is not None

        def forbidden(*_args: object, **_kwargs: object) -> None:
            pytest.fail("wide packed successor fell back to physical rows")

        with monkeypatch.context() as guard:
            guard.setattr(traces.Pow5SpatialTrace, "issue", forbidden)
            guard.setattr(Pow5OrderedBlockSource, "_geometric_rows", forbidden)
            block = source.next_block(4, 1000)
            assert block.product == _literal("".join(str(5**n) for n in range(50, 54)))
            assert _macro(source) is not None and private_test_attribute(
                source, "_spatial_value"
            )
            assert _source_integer(source, "_value") == _packed(5**53)
    assert ledger.nodes == ledger.entries == 0


def test_live_wide_macro_budget_refusal_falls_back_exactly(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_SPATIAL_MACRO", "1")
    ledger = ResourceLedger(max_nodes=1_000_000)
    with Pow5OrderedBlockSource(ledger, spatial=True) as source:
        while _source_integer(source, "_width") < 32:
            source.next_block(1, 200)
        _source_trace(source).issue(
            _source_integer(source, "_value"), _source_integer(source, "_width"), 4
        )
        source.next_block(4, 1000)
        ledger.max_cache_entries = ledger.entries
        block = source.next_block(4, 1000)
        assert block.product == _literal("".join(str(5**n) for n in range(50, 54)))
        assert (
            not private_test_attribute(source, "_spatial_value")
            and _macro(source) is None
        )
    assert ledger.nodes == ledger.entries == 0


def test_cold_settled_source_enters_wide_macro_without_preissued_response(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_SPATIAL_MACRO", "1")
    ledger = ResourceLedger(max_nodes=1_000_000)
    with Pow5OrderedBlockSource(ledger, spatial=True) as source:
        while _source_integer(source, "_width") < 26:
            source.next_block(1, 200)
        assert _macro(source) is None

        def forbidden(*_args: object, **_kwargs: object) -> None:
            pytest.fail("admitted macro rediscovered an optional prior hit")

        monkeypatch.setattr(traces.Pow5SpatialTrace, "has_ordered_hit", forbidden)
        for width_threshold in (26, 33):
            while _source_integer(source, "_width") < width_threshold:
                source.next_block(4, 1000)
            first = _source_integer(source, "_exponent") + 1
            block = source.next_block(4, 1000)
            assert block.product == _literal(
                "".join(str(5**n) for n in range(first, first + 4))
            )
            assert _macro(source) is not None
        assert _macro(source) is not None and private_test_attribute(
            source, "_spatial_value"
        )
        assert _source_integer(source, "_value") == _packed(
            5 ** _source_integer(source, "_exponent")
        )
    assert ledger.nodes == ledger.entries == 0


def test_cold_macro_rejects_a_closed_trace_before_budget_fallback(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_CF_SPATIAL_MACRO", "1")
    ledger = ResourceLedger(max_nodes=1_000_000)
    with Pow5OrderedBlockSource(ledger, spatial=True) as source:
        while _source_integer(source, "_width") < 26:
            source.next_block(1, 200)
        _source_trace(source).close()
        ledger.max_nodes = ledger.nodes
        with pytest.raises(RuntimeError, match="spatial trace is closed"):
            source.next_block(4, 1000)
    assert ledger.nodes == ledger.entries == 0
