"""Shallow signatures for live ledger roots."""

from __future__ import annotations

from collections.abc import (
    Callable,
    Iterable,
    Mapping,
    MutableSequence,
    MutableSet,
    Sized,
)
from dataclasses import fields, is_dataclass
from typing import cast
from weakref import ReferenceType, ref

from number_compiler.arithmetic.contracts.input_validation import is_exact_object_tuple


class _WeakIdentity:
    """Compare live referents by identity, never by user-defined equality."""

    def __init__(self, value: object) -> None:
        self.reference: ReferenceType[object] = ref(value)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, _WeakIdentity):
            return NotImplemented
        value = self.reference()
        return value is not None and value is other.reference()


def _immutable_token(value: object, pinned: Callable[[object], bool]) -> object:
    """Build a bounded token without retaining arbitrary owner graphs."""
    # Frozen records are expanded only within the same strict traversal budget.
    # An ArenaToken is retained only as a tiny vetted identity, never an arbitrary
    # user graph; its label is included to detect low-level field mutation.
    from number_compiler.arithmetic.contracts.scoped_handles import ArenaToken

    pending = [value]
    tokens: list[object] = []
    while pending:
        if len(tokens) >= 128:
            return object()
        current = pending.pop()
        if pinned(current):
            tokens.append(("pinned", id(current)))
        elif type(current) is object:
            tokens.append((object, current))
        elif isinstance(current, ReferenceType):
            target = cast(ReferenceType[object], current)()
            if target is None:
                return object()
            tokens.append(_WeakIdentity(target))
        elif is_exact_object_tuple(current):
            if len(current) > 127 - len(tokens) - len(pending):
                return object()
            tokens.append((tuple, len(current)))
            pending.extend(reversed(current))
        elif type(current) is ArenaToken:
            if type(current.label) is not str or len(current.label) > 512:
                return object()
            tokens.append((ArenaToken, current, current.label))
        elif (
            is_dataclass(current)
            and not isinstance(current, type)
            and getattr(
                type(current).__dict__.get("__dataclass_params__"), "frozen", False
            )
            is True
        ):
            try:
                tokens.append(_WeakIdentity(current))
                continue
            except TypeError:
                pass
            record_fields = fields(current)
            if len(record_fields) > 127 - len(tokens) - len(pending):
                return object()
            tokens.append((type(current), len(record_fields)))
            pending.extend(
                getattr(current, field.name) for field in reversed(record_fields)
            )
        elif current is None or type(current) in (bool, int, str, bytes):
            if isinstance(current, int) and current.bit_length() > 4096:
                return object()
            if isinstance(current, (str, bytes)) and len(current) > 512:
                return object()
            tokens.append((type(current), current))
        else:
            # Built-in mutable containers have no reliable shallow identity or
            # epoch; keep them nonreusable, including when nested in tuples.
            if isinstance(current, (Mapping, MutableSequence, MutableSet, frozenset)):
                return object()
            try:
                tokens.append(_WeakIdentity(current))
            except TypeError:
                return object()
    return tuple(tokens)


def _root_identity(row: tuple[int, tuple[tuple[str, object], ...]]) -> int:
    return row[0]


def root_audit_signature(
    roots: Iterable[object], *, pinned: Callable[[object], bool]
) -> tuple[object, ...]:
    """Describe roots without trusting recycled ids or retaining unowned graphs.

    Factory-issued stores remain held by their ledger and invalidate its
    mutation epoch. Other fields use bounded immutable records or weak identity.
    Ordinary mutable containers force a fresh audit; nested owner mutations
    require an explicit fresh audit.
    """
    rows: list[tuple[int, tuple[tuple[str, object], ...]]] = []
    for root in roots:
        try:
            attributes = dict(vars(root))
        except TypeError:
            attributes = {}
        for cls in type(root).__mro__:
            slots = cls.__dict__.get("__slots__", ())
            if isinstance(slots, str):
                slots = (slots,)
            for name in slots:
                if name in ("__dict__", "__weakref__") or name in attributes:
                    continue
                if name.startswith("__") and not name.endswith("__"):
                    name = "_" + cls.__name__.lstrip("_") + name
                try:
                    attributes[name] = getattr(root, name)
                except AttributeError:
                    continue
        fields: list[tuple[str, object]] = []
        for name, value in attributes.items():
            token: object
            if pinned(value):
                try:
                    size = len(value) if isinstance(value, Sized) else None
                except (RuntimeError, TypeError, ValueError):
                    size = None
                token = ("pinned", id(value), size)
            else:
                token = _immutable_token(value, pinned)
            fields.append((name, token))
        rows.append((id(root), tuple(sorted(fields))))
    return tuple(sorted(rows, key=_root_identity))


__all__ = ["root_audit_signature"]
