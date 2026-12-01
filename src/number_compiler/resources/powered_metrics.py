"""One named projection of a captured index snapshot into powered-term views."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import fields
from typing import TypeVar, cast

from number_compiler.resources.metric_keys import collatz as _collatz_keys
from number_compiler.resources.metric_records import LedgerMetrics
from number_compiler.resources.unindexed_metrics import UnindexedMetrics

_MetricT = TypeVar("_MetricT", bound=LedgerMetrics)


def project_powered_metrics(
    kind: type[_MetricT],
    point: UnindexedMetrics,
    **metadata: object,
) -> _MetricT:
    """Forward all engine fields once, without positional placeholders/audits."""
    names = {field.name for field in fields(kind)}
    if not metadata.keys() <= names:
        raise ValueError("unknown powered metric metadata")
    observed = {field.name: getattr(point, field.name) for field in fields(point)}
    values = dict(metadata)
    for name in names - values.keys():
        if name in observed:
            values[name] = observed[name]
        elif name == _collatz_keys.COLLATZ_PHYSICAL_FACTORED_OUTPUT_COMPILATIONS:
            values[name] = point.resource_work_counters.get(name, 0)
        else:
            raise ValueError(f"powered metric has no observation: {name}")
    constructor = cast(Callable[..., _MetricT], kind)
    return constructor(**values)


__all__ = ["project_powered_metrics"]
