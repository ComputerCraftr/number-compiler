"""Source classifier and ordered-row decoding shared by Future formats."""

from __future__ import annotations

from collections.abc import Callable, Mapping
from dataclasses import dataclass
from hashlib import sha256
from types import MappingProxyType
from typing import Final, Literal, cast

from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list_instance,
)
from number_compiler.sequences.comma.artifact_json import canonical_json_bytes
from number_compiler.sequences.comma.boundary_chart import PERIOD
from number_compiler.sequences.comma.future_source_mdd import (
    MAX_NODES,
    RADICES,
    FutureSourceMDD,
    SourceBranch,
    SourceLeaf,
    SourceNode,
)

FutureControlKind = Literal["fork", "landmine"]
FutureClassRow = tuple[int | None, int | None]


@dataclass(frozen=True, slots=True)
class FutureControl:
    """Exact terminal class control carried by one checked quotient row."""

    kind: FutureControlKind
    fork_coefficient: int | None

    def __post_init__(self) -> None:
        if type(self.kind) is not str:
            raise ValueError("unknown future class control")
        if self.kind == "fork":
            if (
                type(self.fork_coefficient) is not int
                or not 2 <= self.fork_coefficient <= 9
            ):
                raise ValueError("future Fork control needs its exact coefficient")
        elif self.kind == "landmine":
            if self.fork_coefficient is not None:
                raise ValueError("future Landmine control cannot carry a coefficient")
        else:
            raise ValueError("unknown future class control")


SOURCE_COUNT: Final[int] = 2 * 8 * PERIOD
FUTURE_SOURCE_UNIVERSE: Final[str] = "kind=N,Z; a=2..9; residue=0..923; nested-order"
WorkCharger = Callable[[int], None]


def decode_control_and_children(
    raw_control: object, raw_row: object, *, class_count: int
) -> tuple[FutureControl, FutureClassRow]:
    """Validate a terminal and preserve its two ordered child slots."""
    if not is_object_list_instance(raw_control) or len(raw_control) != 2:
        raise ValueError("future class control is malformed")
    kind, coefficient = raw_control
    if type(kind) is not str:
        raise ValueError("future class control is neither Fork nor Landmine")
    if kind == "fork":
        if type(coefficient) is not int or not 2 <= coefficient <= 9:
            raise ValueError("future Fork control needs its exact coefficient")
        control = FutureControl("fork", coefficient)
    elif kind == "landmine":
        if coefficient is not None:
            raise ValueError("future Landmine control cannot carry a coefficient")
        control = FutureControl("landmine", coefficient)
    else:
        raise ValueError("future class control is neither Fork nor Landmine")
    if not is_object_list_instance(raw_row) or len(raw_row) != 2:
        raise ValueError("future class row must preserve two ordered slots")
    children: list[int | None] = []
    for target in raw_row:
        if target is None:
            children.append(None)
        elif type(target) is int and 0 <= target < class_count:
            children.append(target)
        else:
            raise ValueError("future ordered child leaves the class table")
    if control.kind == "landmine" and children != [None, None]:
        raise ValueError("future Landmine row carries child edges")
    if control.kind == "fork" and any(child is None for child in children):
        raise ValueError("future Fork row lost an ordered child")
    return control, (children[0], children[1])


def future_candidate_sha256(record: Mapping[str, object]) -> str:
    """Hash a record after its caller charged bounded structural parsing."""
    if type(record) not in (dict, MappingProxyType) or any(
        type(key) is not str for key in record
    ):
        raise TypeError("future candidate must be a string-keyed mapping")
    canonical_record = (
        dict(cast(Mapping[str, object], record))
        if type(record) is MappingProxyType
        else record
    )
    return sha256(canonical_json_bytes(canonical_record)).hexdigest()


def charge_work_amount(charge: WorkCharger, amount: int) -> None:
    if not callable(charge):
        raise TypeError("future provider operation requires a work charger")
    if type(amount) is not int or amount <= 0:
        raise ValueError("future provider work charge must be positive")
    charge(amount)


def decode_source_mdd(
    record: Mapping[str, object], *, class_count: int, charge_work: WorkCharger
) -> FutureSourceMDD:
    """Decode and charge a canonical, fully reachable source classifier."""
    raw_radices = record.get("source_radices")
    raw_roots = record.get("source_roots")
    raw_nodes = record.get("source_nodes")
    if (
        not is_object_list_instance(raw_radices)
        or any(type(radix) is not int for radix in raw_radices)
        or raw_radices != list(RADICES)
    ):
        raise ValueError("future source radices differ from the contract")
    if not is_object_list_instance(raw_roots) or not is_object_list_instance(raw_nodes):
        raise TypeError("future source roots and nodes must be arrays")
    if len(raw_roots) != 16 or not 0 < len(raw_nodes) <= MAX_NODES:
        raise ValueError("future source MDD exceeds its node bound")
    charge_work_amount(charge_work, len(raw_nodes) * 28 + 3 * class_count + 16)
    nodes: list[SourceNode] = []
    for row in raw_nodes:
        if not is_object_list_instance(row):
            raise ValueError("future source MDD row is malformed")
        if len(row) == 1 and type(row[0]) is int:
            nodes.append(SourceLeaf(row[0]))
        elif (
            len(row) == 2
            and type(row[0]) is int
            and 0 <= row[0] < len(RADICES)
            and is_object_list_instance(row[1])
            and len(row[1]) == RADICES[row[0]]
            and all(type(child) is int for child in row[1])
        ):
            nodes.append(
                SourceBranch(
                    row[0], tuple(child for child in row[1] if type(child) is int)
                )
            )
        else:
            raise ValueError("future source MDD row is malformed")
    if any(type(root) is not int for root in raw_roots):
        raise ValueError("future source MDD roots are malformed")
    class_ids = FutureSourceMDD(
        tuple(nodes), tuple(root for root in raw_roots if type(root) is int)
    )
    if not class_ids.validate(class_count):
        raise ValueError("future source MDD violates its structural contract")
    return class_ids
