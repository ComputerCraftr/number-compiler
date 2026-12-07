"""Bounded canonical decoding for FutureCID class tables."""

from __future__ import annotations

from collections.abc import Callable, Mapping
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
from typing import Final

from number_compiler.arithmetic.contracts.input_validation import (
    is_mapping_instance,
    is_object_list_instance,
    is_runtime_instance,
)
from number_compiler.resources.bounded_json import NodeReserver
from number_compiler.sequences.comma.artifact_json import (
    MAX_CANDIDATE_BYTES,
    MAX_CANDIDATE_JSON_DEPTH,
    MAX_CANDIDATE_JSON_NODES,
    canonical_json_bytes,
    decode_future_candidate_json,
    preflight_future_candidate,
    reject_duplicate_keys,
)
from number_compiler.sequences.comma.future_codec_common import (
    FUTURE_SOURCE_UNIVERSE,
    SOURCE_COUNT,
    FutureClassRow,
    FutureControl,
    WorkCharger,
    charge_work_amount,
    decode_control_and_children,
    decode_source_mdd,
    future_candidate_sha256,
)
from number_compiler.sequences.comma.future_source_mdd import FutureSourceMDD


@dataclass(frozen=True, slots=True)
class FutureClass:
    """A ranked row of an untrusted historical candidate."""

    control: FutureControl
    ordered_children: FutureClassRow
    rank: int | None


# Untrusted historical proposals used by independent parser and benchmark checks.
M204_SOURCE_DATA: Final[Path] = Path(__file__).parent / "data/m204_candidate_data.ML"
M204_GRAPH_DATA: Final[Path] = (
    Path(__file__).parent / "data/semantic_future_m204_graph_data.ML"
)

FUTURE_CANDIDATE_FORMAT: Final[str] = "comma-semantic-future-candidate-v3"
FUTURE_CANDIDATE_AUTHORITY: Final[str] = "untrusted-source-derived-candidate"
RECORD_FIELDS: Final[frozenset[str]] = frozenset(
    {
        "format",
        "authority",
        "state_universe",
        "source_radices",
        "source_roots",
        "source_nodes",
        "controls",
        "ordered_children",
        "class_rank_candidate",
    }
)
BeforeCandidateParse = Callable[[Mapping[str, object]], None]
ReserveDecodedShape = Callable[[Mapping[str, object]], None]


@dataclass(frozen=True, slots=True)
class ParsedFutureCandidate:
    """Structurally checked candidate data with no runtime authority."""

    source_classes: FutureSourceMDD
    classes: tuple[FutureClass, ...]
    artifact_sha256: str


def decode_class_rows(
    raw_controls: list[object],
    raw_children: list[object],
    raw_ranks: list[object],
    class_count: int,
) -> tuple[FutureClass, ...]:
    """Decode exactly two ordered children and one optional rank per class."""
    result: list[FutureClass] = []
    for raw_control, raw_row, raw_rank in zip(
        raw_controls, raw_children, raw_ranks, strict=True
    ):
        control, children = decode_control_and_children(
            raw_control, raw_row, class_count=class_count
        )
        if raw_rank is None:
            rank = None
        elif type(raw_rank) is int and raw_rank >= 0:
            rank = raw_rank
        else:
            raise ValueError("future rank must be a nonnegative integer or null")
        result.append(FutureClass(control, children, rank))
    return tuple(result)


def parse_future_candidate(
    record: Mapping[str, object], *, charge_work: WorkCharger
) -> ParsedFutureCandidate:
    """Check bounded JSON structure without granting provider authority."""
    snapshot = preflight_future_candidate(record, charge_work=charge_work)
    return parse_preflighted_future_candidate(snapshot, charge_work=charge_work)


def parse_future_candidate_file(
    path: Path,
    *,
    charge_work: WorkCharger,
    before_parse: BeforeCandidateParse | None = None,
    reserve_nodes: NodeReserver | None = None,
    reserve_decoded_shape: ReserveDecodedShape | None = None,
) -> ParsedFutureCandidate:
    """Read and validate one bounded canonical candidate file."""
    if not is_runtime_instance(path, Path):
        raise TypeError("future candidate path must be a pathlib Path")
    size = path.stat().st_size
    if size > MAX_CANDIDATE_BYTES:
        raise ValueError("future candidate exceeds the bounded input size")
    estimated_work = max(1, (size + 65_535) // 65_536)
    charge_work_amount(charge_work, estimated_work)
    with path.open("rb") as stream:
        payload = stream.read(MAX_CANDIDATE_BYTES + 1)
    actual_work = max(1, (len(payload) + 65_535) // 65_536)
    if actual_work > estimated_work:
        charge_work_amount(charge_work, actual_work - estimated_work)
    raw_record = decode_future_candidate_json(payload)
    snapshot = preflight_future_candidate(
        raw_record,
        charge_work=charge_work,
        reserve_nodes=reserve_nodes,
    )
    if payload != canonical_json_bytes(snapshot):
        raise ValueError("future candidate JSON is not in canonical form")
    if before_parse is not None:
        before_parse(raw_record)
    if reserve_decoded_shape is not None:
        reserve_decoded_shape(snapshot)
    return parse_preflighted_future_candidate(
        snapshot,
        charge_work=charge_work,
        artifact_sha256=sha256(payload).hexdigest(),
    )


def parse_preflighted_future_candidate(
    record: Mapping[str, object],
    *,
    charge_work: WorkCharger,
    artifact_sha256: str | None = None,
) -> ParsedFutureCandidate:
    """Decode a record after its JSON shape and serialized size were bounded."""
    source_classes, classes = validate_record(record, charge_work=charge_work)
    digest = (
        future_candidate_sha256(record) if artifact_sha256 is None else artifact_sha256
    )
    return ParsedFutureCandidate(source_classes, classes, digest)


def validate_record(
    record: Mapping[str, object], *, charge_work: WorkCharger
) -> tuple[FutureSourceMDD, tuple[FutureClass, ...]]:
    """Validate a candidate's exact fields and decode its ordered class table."""
    if not is_mapping_instance(record) or any(type(key) is not str for key in record):
        raise TypeError("future candidate must be a string-keyed object")
    if frozenset(record) != RECORD_FIELDS:
        raise ValueError("future candidate fields differ from the supported schema")
    if record.get("format") != FUTURE_CANDIDATE_FORMAT:
        raise ValueError("unsupported semantic future candidate version")
    if record.get("authority") != FUTURE_CANDIDATE_AUTHORITY:
        raise ValueError("future candidate producer authority marker is unsupported")
    if record.get("state_universe") != FUTURE_SOURCE_UNIVERSE:
        raise ValueError("future candidate source universe differs from the contract")

    raw_controls = record.get("controls")
    raw_children = record.get("ordered_children")
    raw_ranks = record.get("class_rank_candidate")
    if not is_object_list_instance(raw_controls) or not is_object_list_instance(
        raw_children
    ):
        raise TypeError("future controls and ordered children must be arrays")
    if not is_object_list_instance(raw_ranks):
        raise TypeError("future candidate ranks must be an array")
    class_count = len(raw_controls)
    if not 0 < class_count <= SOURCE_COUNT:
        raise ValueError("future class table has an invalid bounded size")
    if len(raw_children) != class_count or len(raw_ranks) != class_count:
        raise ValueError("future class controls, children, and ranks differ in size")
    class_ids = decode_source_mdd(
        record, class_count=class_count, charge_work=charge_work
    )
    classes = decode_class_rows(raw_controls, raw_children, raw_ranks, class_count)

    return class_ids, classes


__all__ = [
    "canonical_json_bytes",
    "charge_work_amount",
    "decode_class_rows",
    "FUTURE_CANDIDATE_AUTHORITY",
    "FUTURE_CANDIDATE_FORMAT",
    "FUTURE_SOURCE_UNIVERSE",
    "MAX_CANDIDATE_BYTES",
    "MAX_CANDIDATE_JSON_DEPTH",
    "MAX_CANDIDATE_JSON_NODES",
    "ParsedFutureCandidate",
    "parse_future_candidate",
    "parse_future_candidate_file",
    "parse_preflighted_future_candidate",
    "preflight_future_candidate",
    "reject_duplicate_keys",
    "SOURCE_COUNT",
    "validate_record",
]
