"""Finite prefix descriptors keep source issuance separate from structural identity."""

from dataclasses import replace

import pytest

from number_compiler.arithmetic.contracts.family_identity import FamilyId
from number_compiler.hashlife.interfaces.border_macros import BorderMacroKind
from number_compiler.sequences.five_reverse.prefix_admission import (
    FivePrefixSignature,
    issue_five_prefix,
)
from number_compiler.sequences.five_reverse.term import FiveReverseTerm


def test_multi_channel_prefix_menu_is_conditional_and_source_bound() -> None:
    with FiveReverseTerm(201, 0, max_steps=2, max_state_bits=64) as term:
        admission = term.admit_source_prefix(2)
        assert admission is not None
        assert admission.identity.family is FamilyId.FIVE_REVERSE
        assert admission.identity.kind is BorderMacroKind.EDGE
        assert type(admission.identity.checked_signature()) is FivePrefixSignature
        choices = admission.choices(term)
        assert tuple(choice.carry for choice in choices) == (0, 1, 2, 3, 4)
        assert tuple(choice.prefix for choice in choices) == (75, 76, 77, 78, 79)
        assert tuple(choice.physical_width for choice in choices) == (2, 2, 2, 2, 2)
        assert admission.exact_prefix(term) is None
        # This finite menu does not identify or authorize a physical child.
        assert admission.validate(term).width_effect is not None


def test_singleton_and_foreign_or_stale_owner_refusal() -> None:
    term = FiveReverseTerm(25801, 0, max_steps=2, max_state_bits=64)
    foreign = FiveReverseTerm(25801, 0, max_steps=2, max_state_bits=64)
    try:
        admission = term.admit_source_prefix(3)
        assert admission is not None and admission.exact_prefix(term) == 312
        foreign_admission = foreign.admit_source_prefix(3)
        assert foreign_admission is not None
        assert admission.identity == foreign_admission.identity
        with pytest.raises(ValueError, match="another owner"):
            admission.validate(foreign)
        term.dispose()
        with pytest.raises(ValueError, match="disposed"):
            admission.validate(term)
    finally:
        term.dispose()
        foreign.dispose()


def test_forged_source_or_menu_is_rejected() -> None:
    with FiveReverseTerm(201, 0, max_steps=2, max_state_bits=64) as term:
        admission = term.admit_source_prefix(2)
        assert admission is not None
        result = object.__getattribute__(admission, "_result")
        forged = replace(result, per_carry=(1, 1, 1, 1, 1))
        issuer = object.__getattribute__(admission, "_issuer")
        with pytest.raises((TypeError, ValueError)):
            issue_five_prefix(term, issuer, True)
        object.__setattr__(admission, "_result", forged)
        with pytest.raises(ValueError, match="no longer matches"):
            admission.choices(term)


def test_no_admission_when_width_or_source_is_refused() -> None:
    with FiveReverseTerm(11000, 0, max_steps=2, max_state_bits=64) as term:
        assert term.admit_source_prefix(2) is None
    with FiveReverseTerm(10500, 0, max_steps=2, max_state_bits=64) as term:
        admission = term.admit_source_prefix(2)
        assert admission is not None and admission.exact_prefix(term) == 25
        assert admission.validate(term).initial_nonoverlap_clearance == 0
        with pytest.raises(ValueError, match="lacks a source-bound guard"):
            admission.prefix_selection(term, 2)


def test_singleton_head_does_not_reissue_the_source_guard() -> None:
    assert 5 * int(str(25801)[::-1]) == 54260
    assert 5 * int(str(54260)[::-1]) == 31225
    with FiveReverseTerm(25801, 0, max_steps=2, max_state_bits=64) as term:
        admission = term.admit_source_prefix(3)
        assert admission is not None
        assert admission.exact_prefix(term) == 312
        assert admission.validate(term).initial_nonoverlap_clearance == 1
        assert admission.prefix_selection(term, 1).copies == 1
        with pytest.raises(ValueError, match="lacks a source-bound guard"):
            admission.prefix_selection(term, 2)
    with FiveReverseTerm(31225, 0, max_steps=2, max_state_bits=64) as target:
        next_admission = target.admit_source_prefix(3)
        assert next_admission is not None
        assert next_admission.exact_prefix(target) == 280
        with pytest.raises(ValueError, match="lacks a source-bound guard"):
            next_admission.prefix_selection(target, 2)


def test_width_effect_does_not_map_next_source_clearance() -> None:
    observations: list[int] = []
    for source, first, second in (
        (2580003, 15004260, 31200255),
        (2580004, 20004260, 31200010),
    ):
        assert 5 * int(str(source)[::-1]) == first
        assert 5 * int(str(first)[::-1]) == second
        with FiveReverseTerm(source, 0, max_steps=2, max_state_bits=128) as term:
            admission = term.admit_source_prefix(3)
            assert admission is not None
            width = admission.physical_width(term)
            assert width is not None
            assert width.initial_nonoverlap_clearance == 3
            assert (width.effect.delta, width.effect.minimum) == (1, 0)
            assert admission.exact_prefix(term) == 312
        with FiveReverseTerm(second, 0, max_steps=2, max_state_bits=128) as target:
            next_admission = target.admit_source_prefix(3)
            assert next_admission is not None
            clearance = next_admission.validate(target).initial_nonoverlap_clearance
            assert clearance is not None
            observations.append(clearance)
    assert observations == [4, 3]


def test_admission_does_not_keep_owner_alive() -> None:
    import gc
    import weakref

    term = FiveReverseTerm(25801, 0, max_steps=2, max_state_bits=64)
    admission = term.admit_source_prefix(3)
    assert admission is not None
    owner_ref = weakref.ref(term)
    term.dispose()
    del term
    gc.collect()
    assert owner_ref() is None
    owner_ref = object.__getattribute__(admission, "_owner")
    assert owner_ref() is None


def test_mutated_owner_binding_does_not_reuse_admission() -> None:
    with FiveReverseTerm(25801, 0, max_steps=2, max_state_bits=64) as term:
        admission = term.admit_source_prefix(3)
        assert admission is not None
        term.seed = 25802
        try:
            with pytest.raises(ValueError, match="binding changed"):
                admission.validate(term)
        finally:
            term.seed = 25801


@pytest.mark.parametrize(
    ("source", "first", "second", "residue"),
    [
        (201, 510, 75, 2),
        (211, 560, 325, 12),
        (301, 515, 2575, 3),
        (25801, 54260, 31225, 12),
        (2580100, 54260, 31225, 12),
    ],
)
def test_issued_suffix_width_and_two_step_margin(
    source: int, first: int, second: int, residue: int
) -> None:
    with FiveReverseTerm(source, 0, max_steps=2, max_state_bits=128) as term:
        admission = term.admit_source_prefix(3 if source >= 10000 else 2)
        assert admission is not None
        observed = admission.physical_width(term)
        assert observed is not None
        widths = (len(str(source)), len(str(first)), len(str(second)))
        assert (
            observed.source_width,
            observed.first_width,
            observed.second_width,
        ) == widths
        assert observed.reversed_mod20 == residue
        assert observed.effect.delta == widths[2] - widths[0]
        assert observed.effect.minimum == min(
            0, widths[1] - widths[0], widths[2] - widths[0]
        )


def test_width_observation_refuses_foreign_closed_or_modified_source() -> None:
    term = FiveReverseTerm(201, 0, max_steps=2, max_state_bits=64)
    foreign = FiveReverseTerm(201, 0, max_steps=2, max_state_bits=64)
    try:
        admission = term.admit_source_prefix(2)
        assert admission is not None
        with pytest.raises(ValueError, match="another owner"):
            admission.physical_width(foreign)
        term.seed = 211
        with pytest.raises(ValueError, match="binding changed"):
            admission.physical_width(term)
        term.seed = 201
        term.dispose()
        with pytest.raises(ValueError, match="disposed"):
            admission.physical_width(term)
    finally:
        term.dispose()
        foreign.dispose()


def test_single_digit_width_is_not_a_prefix_guard_admission() -> None:
    assert 5 * int(str(20)[::-1]) == 10
    assert 5 * int(str(10)[::-1]) == 5
    with FiveReverseTerm(20, 0, max_steps=2, max_state_bits=64) as term:
        assert term.admit_source_prefix(2) is None


@pytest.mark.validation
def test_reachable_prefix_menu_widths_are_source_bound_for_one_step() -> None:
    from collections import deque

    from number_compiler.arithmetic.fields.prefix_channels import GuardPrecision
    from number_compiler.sequences.five_reverse.prefix_guard import prefix_transition

    seen = {258}
    pending: deque[int] = deque((258,))
    while pending:
        prefix = pending.popleft()
        for inlet in (0, 1):
            result = prefix_transition(prefix, 3, inlet)
            assert result is not None
            for child in result.per_carry:
                if child not in seen:
                    seen.add(child)
                    pending.append(child)
    assert len(seen) == 170
    checked = 0
    for prefix in seen:
        for inlet in (0, 1):
            for zeros in range(3):
                source = (100 * prefix + 10 * inlet + 1) * 10**zeros
                with FiveReverseTerm(
                    source, 0, max_steps=2, max_state_bits=256
                ) as term:
                    issued = term.admit_source_prefix(3)
                    assert issued is not None
                    width = issued.physical_width(term)
                    assert width is not None
                    first = 5 * int(str(source)[::-1])
                    second = 5 * int(str(first)[::-1])
                    assert (width.first_width, width.second_width) == (
                        len(str(first)),
                        len(str(second)),
                    )
                    selection = issued.prefix_selection(term, 1)
                    assert selection.copies == 1
                    assert selection.channel_limits[0][2] is GuardPrecision.CONSERVATIVE
                    with pytest.raises(ValueError, match="lacks a source-bound guard"):
                        issued.prefix_selection(term, 2)
                    checked += 1
    assert checked == 1020
