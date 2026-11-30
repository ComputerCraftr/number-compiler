"""Physical continuation remains a fail-closed, untrusted candidate."""

from typing import cast

import pytest

from number_compiler.sequences.comma.artifact_json import (
    canonical_json_bytes,
)
from number_compiler.sequences.comma.boundary_quotient import BoundaryState
from number_compiler.sequences.comma.future_codec_common import (
    FUTURE_SOURCE_UNIVERSE,
)
from number_compiler.sequences.comma.future_live_graph import (
    LIVE_GRAPH_AUTHORITY,
    LIVE_GRAPH_FORMAT,
)
from number_compiler.sequences.comma.physical_nth_candidate import (
    physical_nth_candidate,
    source20_nth_candidate,
)


def _record() -> dict[str, object]:
    roots = [2] * 16
    roots[0] = 0  # N2
    roots[5] = 1  # N7
    return {
        "format": LIVE_GRAPH_FORMAT,
        "authority": LIVE_GRAPH_AUTHORITY,
        "state_universe": FUTURE_SOURCE_UNIVERSE,
        "source_radices": [3, 4, 7, 11],
        "source_roots": roots,
        "source_nodes": [[0], [1], [2]],
        "controls": [["fork", 7], ["fork", 2], ["landmine", None]],
        "ordered_children": [[1, 2], [0, 2], [None, None]],
        "live_classes": [True, True, False],
    }


def _payload(record: dict[str, object] | None = None) -> bytes:
    return canonical_json_bytes(_record() if record is None else record)


def _nth(graph: bytes, source: BoundaryState, exponent: int, index: int) -> int:
    return physical_nth_candidate(
        graph,
        source,
        exponent,
        index,
        charge_work=lambda _: None,
        charge_bits=lambda _: None,
    )


def test_n2_terminal_and_next_live_north_child() -> None:
    graph = _payload()
    source = BoundaryState("N", 2, 10)
    assert _nth(graph, source, 10, 0) == 19999999999
    assert _nth(graph, source, 10, 143298005692) == 6999999999963
    assert _nth(graph, source, 10, 143298005693) == 6999999999999
    assert _nth(graph, source, 10, 143298005694) == 7000000000096


def test_rejects_mismatched_control_and_ordered_child() -> None:
    record = _record()
    cast(list[list[object]], record["controls"])[0] = ["fork", 8]
    with pytest.raises(ValueError, match="coefficient"):
        _nth(_payload(record), BoundaryState("N", 2, 10), 10, 0)
    record = _record()
    cast(list[list[object]], record["ordered_children"])[0] = [2, 1]
    with pytest.raises(ValueError, match="ordered class"):
        _nth(_payload(record), BoundaryState("N", 2, 10), 10, 0)


def test_rejects_dead_landmine_and_bad_inputs() -> None:
    graph = _payload()
    with pytest.raises(ValueError, match="landmine"):
        _nth(graph, BoundaryState("Z", 7, 12), 12, 0)
    record = _record()
    cast(list[int], record["source_roots"])[0] = 2
    cast(list[int], record["source_roots"])[1] = 0
    with pytest.raises(ValueError, match="no live"):
        _nth(_payload(record), BoundaryState("N", 2, 10), 10, 0)
    for exponent, index in [(9, 0), (10, -1), (10, True)]:
        with pytest.raises(ValueError):
            _nth(graph, BoundaryState("N", 2, 10), exponent, index)
    with pytest.raises(TypeError, match="chargers"):
        physical_nth_candidate(
            graph,
            BoundaryState("N", 2, 10),
            10,
            0,
            charge_work=None,  # type: ignore[arg-type]
            charge_bits=lambda _: None,
        )


def test_exact_bytes_reject_noncanonical_or_mutable_input() -> None:
    source = BoundaryState("N", 2, 10)
    payload = _payload()
    with pytest.raises(ValueError, match="canonical"):
        _nth(payload.rstrip(), source, 10, 0)
    with pytest.raises(ValueError, match="duplicate"):
        duplicate = payload.replace(
            b'{"authority":', b'{"authority":null,"authority":', 1
        )
        _nth(duplicate, source, 10, 0)
    with pytest.raises(TypeError, match="immutable bytes"):
        _nth(bytearray(payload), source, 10, 0)  # type: ignore[arg-type]


def test_source_mutation_during_charge_is_rejected() -> None:
    graph = _payload()
    source = BoundaryState("N", 2, 10)

    def mutate(_: int) -> None:
        object.__setattr__(source, "a", 3)

    with pytest.raises(PermissionError, match="source changed"):
        physical_nth_candidate(
            graph, source, 10, 0, charge_work=mutate, charge_bits=lambda _: None
        )


def test_source20_splices_the_same_north_boundary() -> None:
    def nth(payload: bytes, index: int) -> int:
        return source20_nth_candidate(
            payload, index, charge_work=lambda _: None, charge_bits=lambda _: None
        )

    payload = _payload()
    assert nth(payload, 0) == 20
    assert nth(payload, 19_999) == 1039404
    assert nth(payload, 412987858) == 19999999918
    assert nth(payload, 412987859) == 19999999999
    assert nth(payload, 412987859 + 143298005693) == 6999999999999
    record = _record()
    cast(list[int], record["source_roots"])[8] = 0
    with pytest.raises(ValueError, match="different live slot"):
        nth(_payload(record), 0)
