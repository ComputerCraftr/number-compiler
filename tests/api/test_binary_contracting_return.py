"""Source-bound binary return must agree with the ordinary rational owner."""

from fractions import Fraction
from unittest.mock import patch

from number_compiler.api.number_api import NumberCompiler
from number_compiler.arithmetic.fields.binary_contracting_return import (
    contracting_binary_endpoint,
)
from number_compiler.resources.budget_exhausted import BudgetExhausted


def _outcome(seed: Fraction, ticks: int, bits: int) -> tuple[str, Fraction | None]:
    try:
        result = NumberCompiler(shared_cache=False).nth_rational_reverse_add(
            seed, ticks, 2, max_steps=ticks, max_state_bits=bits
        )
    except BudgetExhausted:
        return "budget", None
    return "ok", result


def test_contracting_binary_owner_matches_literal_source_and_budget() -> None:
    for seed in (Fraction(3, 55), Fraction(56, 55), Fraction(1, 55)):
        for bits in (50, 80, 100, 128, 256, 512):
            with patch(
                "number_compiler.arithmetic.fields.binary_contracting_return.contracting_binary_endpoint",
                return_value=None,
            ):
                expected = _outcome(seed, 128, bits)
            assert _outcome(seed, 128, bits) == expected


def test_contracting_binary_route_uses_actual_return_and_preserves_integer_exit() -> (
    None
):
    source = Fraction(3, 55)
    with patch(
        "number_compiler.arithmetic.fields.binary_contracting_return.contracting_binary_endpoint",
        return_value=None,
    ):
        expected = _outcome(source, 256, 512)
    assert expected[0] == "ok"
    assert contracting_binary_endpoint(source, 256, 512) == expected[1]
    with patch(
        "number_compiler.sequences.double_reverse.rational._periodic_reverse_add_step",
        side_effect=AssertionError("contracting route did not execute"),
    ):
        assert _outcome(source, 256, 512) == expected
    # This source reaches an integer: the periodic owner must decline it.
    assert contracting_binary_endpoint(Fraction(1, 55), 128, 512) is None


def test_contracting_binary_declines_unsupported_sources_and_funding() -> None:
    assert contracting_binary_endpoint(Fraction(3, 55), 128, 10) is None
    assert (
        contracting_binary_endpoint(Fraction(3, 55), 128, 512, discovery_limit=1)
        is None
    )
    assert contracting_binary_endpoint(Fraction(3, 16), 128, 512) is None
    assert contracting_binary_endpoint(Fraction(2), 128, 512) is None


def test_q55_late_actual_guard_stays_strict_at_weak_fixed_boundary() -> None:
    denominator = (1 << 20) - 1
    value = 56 * (denominator // 55)
    seen: dict[tuple[int, int], int] = {}
    states: list[tuple[int, int, int, int]] = []
    while True:
        whole, residue = divmod(value, denominator)
        width = whole.bit_length()
        key = residue, width % 20
        if key in seen:
            entry = seen[key]
            break
        seen[key] = len(states)
        reflected = int(f"{residue:020b}"[::-1], 2)
        following = value + (reflected << width)
        birth = (following // denominator).bit_length() - width
        states.append((value, width, reflected, birth))
        value = following
    cycle = states[entry:]
    births = 0
    forcing = 0
    for _, _, reflected, birth in cycle:
        forcing += reflected << births
        births += birth
    assert (entry, len(cycle), births) == (51, 32, 20)
    fixed = Fraction(forcing, denominator * ((1 << births) - 1))
    actual = Fraction(cycle[0][0], denominator << cycle[0][1])
    boundary_hits = 0
    for _ in range(101):
        current_fixed = fixed
        for _, _, reflected, birth in cycle:
            actual_sum = actual + Fraction(reflected, denominator)
            fixed_sum = current_fixed + Fraction(reflected, denominator)
            if birth == 0 and fixed_sum == 1:
                boundary_hits += 1
                assert actual_sum < 1
            actual = actual_sum / (1 << birth)
            current_fixed = fixed_sum / (1 << birth)
        assert current_fixed == fixed
    assert boundary_hits == 4 * 101


def test_q55_first_refusal_and_neighbors_match_original_owner() -> None:
    from number_compiler.sequences.double_reverse.rational import (
        periodic_reverse_add_step,
    )

    source = Fraction(56, 55)
    for bits in (100, 110, 120):
        value = source
        for tick in range(1, 256):
            try:
                value = periodic_reverse_add_step(value, 2, bits)
            except BudgetExhausted:
                refusal = tick
                break
        else:
            raise AssertionError("expected a first-refusal boundary")
        assert refusal > 128
        for requested in (refusal - 1, refusal, refusal + 1):
            with patch(
                "number_compiler.arithmetic.fields.binary_contracting_return.contracting_binary_endpoint",
                return_value=None,
            ):
                expected = _outcome(source, requested, bits)
            assert _outcome(source, requested, bits) == expected


def test_q55_cli_uses_the_checked_endpoint() -> None:
    import json
    from contextlib import redirect_stdout
    from io import StringIO

    from number_compiler.api.cli import main

    source = Fraction(56, 55)
    with patch(
        "number_compiler.arithmetic.fields.binary_contracting_return.contracting_binary_endpoint",
        return_value=None,
    ):
        status, expected = _outcome(source, 256, 512)
    assert status == "ok"
    output = StringIO()
    with (
        patch(
            "number_compiler.sequences.double_reverse.rational._periodic_reverse_add_step",
            side_effect=AssertionError("periodic fallback was called"),
        ),
        redirect_stdout(output),
    ):
        assert (
            main(
                [
                    "reverse-add",
                    "--base",
                    "2",
                    "--seed",
                    "56/55",
                    "--nth",
                    "256",
                    "--max-state-bits",
                    "512",
                    "--format",
                    "json",
                ],
                shared_cache=False,
            )
            == 0
        )
    assert json.loads(output.getvalue())["value"] == str(expected)


def _literal_q55_reference() -> Fraction:
    """Ticks 256 and one million differ by complete 32-tick returns."""
    assert (10**6 - 256) % 32 == 0
    source = Fraction(56, 55)
    with patch(
        "number_compiler.arithmetic.fields.binary_contracting_return.contracting_binary_endpoint",
        return_value=None,
    ):
        status, expected_value = _outcome(source, 256, 512)
    assert status == "ok" and expected_value is not None
    return expected_value


def test_contracting_fractional_band_uses_modular_action_without_endpoint() -> None:
    from number_compiler.arithmetic.contracts.family_identity import FamilyId
    from number_compiler.sequences.double_reverse.rational import rational_window

    source = Fraction(56, 55)
    expected_value = _literal_q55_reference()
    compiler = NumberCompiler(shared_cache=False)
    for start in (1, 14, 10**6):
        expected = rational_window(expected_value, 2, start, 32)
        with (
            patch(
                "number_compiler.arithmetic.fields.binary_contracting_return.contracting_binary_endpoint",
                side_effect=AssertionError("full endpoint was constructed"),
            ),
            patch(
                "number_compiler.sequences.double_reverse.rational._periodic_reverse_add_step",
                side_effect=AssertionError("periodic fallback was called"),
            ),
        ):
            result = compiler.rational_reverse_band(
                source,
                10**6,
                start,
                32,
                FamilyId.REVERSE_ADD,
                base=2,
                max_steps=10**6,
                max_state_bits=10**6,
            )
        assert result == expected


def test_contracting_fractional_band_preserves_refusal() -> None:
    from number_compiler.arithmetic.contracts.family_identity import FamilyId

    source = Fraction(56, 55)
    compiler = NumberCompiler(shared_cache=False)
    for max_steps, bits in ((255, 512), (256, 100)):
        try:
            compiler.rational_reverse_band(
                source,
                256,
                1,
                12,
                FamilyId.REVERSE_ADD,
                base=2,
                max_steps=max_steps,
                max_state_bits=bits,
            )
        except BudgetExhausted:
            pass
        else:
            raise AssertionError("fractional read bypassed an existing refusal")


def test_contracting_fractional_band_cli_uses_modular_action() -> None:
    import json
    from contextlib import redirect_stdout
    from io import StringIO

    from number_compiler.api.cli import main
    from number_compiler.sequences.double_reverse.rational import rational_window

    endpoint = _literal_q55_reference()
    output = StringIO()
    with (
        patch(
            "number_compiler.arithmetic.fields.binary_contracting_return.contracting_binary_endpoint",
            side_effect=AssertionError("full endpoint was constructed"),
        ),
        patch(
            "number_compiler.sequences.double_reverse.rational._periodic_reverse_add_step",
            side_effect=AssertionError("periodic fallback was called"),
        ),
        redirect_stdout(output),
    ):
        assert (
            main(
                [
                    "reverse-add",
                    "--base",
                    "2",
                    "--seed",
                    "56/55",
                    "--nth",
                    "1000000",
                    "--max-steps",
                    "1000000",
                    "--max-state-bits",
                    "1000000",
                    "--spatial-band-start",
                    "8",
                    "--spatial-band-count",
                    "16",
                    "--no-value",
                    "--format",
                    "json",
                ],
                shared_cache=False,
            )
            == 0
        )
    packet = json.loads(output.getvalue())
    assert packet["value"] is None
    assert packet["info"]["spatial.digit-band"]["digits"] == list(
        rational_window(endpoint, 2, 8, 16)
    )
