"""Shallow signatures for live ledger roots."""

from __future__ import annotations

from collections.abc import Callable, Iterable, Sized

from number_compiler.arithmetic.contracts.input_validation import is_exact_object_tuple


def _immutable_token(value: object) -> object:
    """Describe a small, deeply scalar immutable value without retaining its graph."""
    pending = [value]
    tokens: list[object] = []
    while pending:
        if len(tokens) >= 128:
            return object()
        current = pending.pop()
        if is_exact_object_tuple(current):
            if len(current) > 127 - len(tokens) - len(pending):
                return object()
            tokens.append((tuple, len(current)))
            pending.extend(reversed(current))
        elif current is None or type(current) in (bool, int, str, bytes):
            if isinstance(current, int) and current.bit_length() > 4096:
                return object()
            if isinstance(current, (str, bytes)) and len(current) > 512:
                return object()
            tokens.append((type(current), current))
        else:
            # An ordinary mutable or unknown value has no mutation epoch and
            # cannot safely participate in a reusable shallow root signature.
            return object()
    return tuple(tokens)


def _root_identity(row: tuple[int, tuple[tuple[str, object], ...]]) -> int:
    return row[0]


def root_audit_signature(
    roots: Iterable[object], *, pinned: Callable[[object], bool]
) -> tuple[object, ...]:
    """Describe roots without trusting recycled ids or retaining unowned graphs.

    Factory-issued stores remain held by their ledger and invalidate its
    mutation epoch. Other fields are cacheable only when they are small,
    deeply immutable scalar tuples. Unknown mutable fields force a fresh audit.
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
                token = _immutable_token(value)
            fields.append((name, token))
        rows.append((id(root), tuple(sorted(fields))))
    return tuple(sorted(rows, key=_root_identity))


__all__ = ["root_audit_signature"]
