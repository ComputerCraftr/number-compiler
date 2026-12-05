"""All 209,960 symmetric decimal fields through width eight, explicitly sharded."""

from itertools import product

import pytest

from devtools.experiments.reverse_add import reverse_geometry_context
from devtools.experiments.reverse_add.reverse_geometry_context import (
    ReverseGeometryContext,
)
from devtools.verification.threshold_expressions import Expr
from number_compiler.arithmetic.carry.event_memory import pair_step
from number_compiler.arithmetic.formula import skew_residue_laws


@pytest.mark.parametrize(
    ("width", "first"),
    [(width, None) for width in range(1, 7)]
    + [
        pytest.param(
            width,
            first,
            marks=(pytest.mark.exhaustive, pytest.mark.explicit_exhaustive),
        )
        for width in (7, 8)
        for first in range(19)
    ],
)
@pytest.mark.parametrize(
    ("growth_quotient", "value_quotient"),
    ((False, "crt"), (True, "crt"), (False, "mod9")),
)
def test_geometry_all_symmetric_fields(
    width: int, first: int | None, growth_quotient: bool, value_quotient: str
) -> None:
    context = ReverseGeometryContext(
        width + 1, growth_quotient=growth_quotient, value_quotient=value_quotient
    )
    action = context.primitive()
    alphabets = [range(19)] * (width // 2) + ([range(0, 19, 2)] if width % 2 else [])
    if first is not None:
        alphabets[0] = range(first, first + 1)
    sources = tuple(
        half + (half[:-1] if width % 2 else half)[::-1] for half in product(*alphabets)
    )
    bindings = tuple(context.binding(source) for source in sources)
    observed = context.observe_all(action, bindings)
    expected = tuple(pair_step(source, 10)[0] for source in sources)
    assert observed == expected
    assert len(observed) == 19 ** (width // 2) * (10 if width % 2 else 1) // (
        19 if first is not None else 1
    )


@pytest.mark.parametrize(
    ("growth_quotient", "value_quotient"),
    ((False, "crt"), (True, "crt"), (False, "mod9")),
)
def test_geometry_wide_boundary_fields(
    growth_quotient: bool, value_quotient: str
) -> None:
    # Odd centers and even seams exercise both ends of the decimal pair range.
    fields = (
        (0, 9, 18, 0, 18, 9, 0),
        (18, 0, 9, 18, 9, 0, 18),
        (0, 9, 18, 0, 0, 18, 9, 0),
        (18, 0, 9, 18, 18, 9, 0, 18),
    )
    for width in (7, 8):
        context = ReverseGeometryContext(
            width + 1, growth_quotient=growth_quotient, value_quotient=value_quotient
        )
        selected = tuple(field for field in fields if len(field) == width)
        actual = context.observe_all(
            context.primitive(), tuple(map(context.binding, selected))
        )
        assert actual == tuple(pair_step(field, 10)[0] for field in selected)


def test_batched_observation_checks_each_binding_and_rejects_mutation(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    context = ReverseGeometryContext(6)
    action = context.primitive()
    fields = ((2, 2), (9, 12, 9), (18, 18, 18, 18))
    bindings = tuple(context.binding(field) for field in fields)
    reachable = context.expressions.reachable
    validations = 0

    def count_reachable(roots: tuple[Expr, ...]) -> set[int]:
        nonlocal validations
        validations += 1
        return reachable(roots)

    monkeypatch.setattr(context.expressions, "reachable", count_reachable)
    batched = context.observe_all(action, bindings)
    assert validations == 1
    assert batched == tuple(context.observe(action, binding) for binding in bindings)
    assert validations == 1 + len(bindings)
    with pytest.raises(ValueError, match="incomplete source binding"):
        context.observe_all(action, (bindings[0], ()))

    evaluate = context.expressions.evaluate

    def mutate_owner(
        roots: tuple[Expr, ...], binding: tuple[int, ...]
    ) -> tuple[int, ...]:
        result = evaluate(roots, binding)
        context.expressions.nodes.append(context.expressions.nodes[0])
        return result

    monkeypatch.setattr(context.expressions, "evaluate", mutate_owner)
    with pytest.raises(ValueError, match="geometry changed"):
        context.observe_all(action, bindings)


@pytest.mark.parametrize("value_quotient", ("crt", "mod9"))
def test_symmetric_output_decodes_each_orbit_once(
    value_quotient: str, monkeypatch: pytest.MonkeyPatch
) -> None:
    context = ReverseGeometryContext(6, value_quotient=value_quotient)
    action = context.primitive()
    owner = reverse_geometry_context if value_quotient == "crt" else skew_residue_laws
    name = "decimal_cocycle_value" if value_quotient == "crt" else "skew_pair_value"
    decode = getattr(owner, name)
    calls = 0

    def counted(*args: object) -> int:
        nonlocal calls
        calls += 1
        return int(decode(*args))

    monkeypatch.setattr(owner, name, counted)
    for source in ((1, 5, 6, 5, 1), (18, 9, 0, 9, 18)):
        expected, _ = pair_step(source, 10)
        before = calls
        assert context.observe(action, context.binding(source)) == expected
        assert calls - before == (len(expected) + 1) // 2
