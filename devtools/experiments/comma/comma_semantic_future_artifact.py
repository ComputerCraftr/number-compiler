"""Compact source MDD for untrusted ordered graph proposals."""

from __future__ import annotations

from collections.abc import Sequence

from number_compiler.sequences.comma.future_codec_common import SOURCE_COUNT

_PhaseGroup = tuple[int, tuple[int, ...]]


def source_mdd_fields(source_classes: Sequence[int]) -> dict[str, object]:
    """Compress an independent full source audit; never used during production lookup."""
    if len(source_classes) != SOURCE_COUNT or any(
        type(cid) is not int or not 0 <= cid < SOURCE_COUNT for cid in source_classes
    ):
        raise ValueError("candidate map does not cover its bounded source universe")
    radices = (3, 4, 7, 11)
    nodes: list[list[object]] = []
    interned: dict[tuple[int, ...], int] = {}

    def intern(key: tuple[int, ...]) -> int:
        previous = interned.get(key)
        if previous is not None:
            return previous
        index = len(nodes)
        interned[key] = index
        nodes.append([key[0]] if len(key) == 1 else [key[0], list(key[1:])])
        return index

    roots: list[int] = []
    for slot in range(16):
        offset = slot * 924
        completed: dict[_PhaseGroup, int] = {}
        initial = (0, tuple(range(924)))
        pending: list[tuple[_PhaseGroup, tuple[_PhaseGroup, ...] | None]] = [
            (initial, None)
        ]
        while pending:
            key, child_keys = pending.pop()
            axis, phases = key
            if child_keys is not None:
                children = tuple(completed[child] for child in child_keys)
                completed[key] = (
                    children[0]
                    if all(child == children[0] for child in children)
                    else intern((axis, *children))
                )
                continue
            first = source_classes[offset + phases[0]]
            if all(source_classes[offset + phase] == first for phase in phases):
                completed[key] = intern((first,))
                continue
            if axis == len(radices):
                raise ValueError("candidate phase characters do not determine a class")
            child_keys = tuple(
                (axis + 1, tuple(p for p in phases if p % radices[axis] == r))
                for r in range(radices[axis])
            )
            pending.append((key, child_keys))
            pending.extend((child, None) for child in reversed(child_keys))
        roots.append(completed[initial])
    return {
        "source_radices": list(radices),
        "source_roots": roots,
        "source_nodes": nodes,
    }
