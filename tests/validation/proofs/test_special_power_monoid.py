from random import Random

import pytest

from devtools.experiments.power_numbers import special_primality
from devtools.experiments.power_numbers.special_power_monoid import (
    SpecialPowerProgram,
    build_special_power_program,
)
from devtools.experiments.power_numbers.special_power_reference import (
    SpecialPowerApplication,
    apply_special_power_fold,
    apply_special_power_reference,
)
from devtools.experiments.power_numbers.special_primality import (
    lucas_lehmer_test,
    pepin_band_reference,
    pepin_half_angle_reference,
    pepin_test,
)
from number_compiler.arithmetic.fields.morphism_core import QuadraticPower
from number_compiler.sequences.power_numbers.two_primary_clock import (
    mersenne_norm_one_multiply,
)
from tests.support.private_attributes import private_test_attribute


def _fermat_reference(index: int, source: int, steps: int) -> int:
    width = 1 << index
    modulus = (1 << width) + 1
    value = source % modulus
    for _ in range(steps):
        value = value * value % modulus
    return value


def _mersenne_reference(exponent: int, source: int, steps: int) -> int:
    modulus = (1 << exponent) - 1
    value = source % modulus
    for _ in range(steps):
        value = (value * value - 2) % modulus
    return value


def test_powered_operator_is_the_shared_quadratic_morphism_without_arena_provenance() -> (
    None
):
    for steps in (0, 1, 2, 3, 37, 1_000_003):
        program = build_special_power_program("fermat", 4, steps)
        assert program.steps == steps
        assert isinstance(program.operator, QuadraticPower)
        assert program.operator.depth == steps
        assert program.canonical_key == ("special-power-program", "fermat", 4, steps)
        assert program.construction_compositions <= 2 * max(1, steps.bit_length())
        assert not hasattr(program, "node")
        assert not hasattr(program, "arena_nodes")


def test_raw_specialization_regenerates_intermediate_state_but_charges_every_squaring() -> (
    None
):
    for index in (1, 2, 3):
        width = 1 << index
        for steps in range(width):
            program = build_special_power_program("fermat", index, steps)
            for source in (0, 1, 2, 3, min((1 << width), 17)):
                application = apply_special_power_reference(program, source)
                assert application.value == _fermat_reference(index, source, steps)
                assert application.nonlinear_squarings == steps
                assert program.raw_specialization_lower_bound == steps
                assert program.fast_raw_exact is False

    for exponent in (3, 5, 7):
        for steps in range(exponent):
            program = build_special_power_program("mersenne", exponent, steps)
            for source in (0, 1, 2, 4, 7):
                application = apply_special_power_reference(program, source)
                assert application.value == _mersenne_reference(exponent, source, steps)
                assert application.nonlinear_squarings == steps
                assert program.raw_specialization_lower_bound == steps
                assert program.fast_raw_exact is False


def test_fold_replay_matches_plain_modular_reference_at_boundaries() -> None:
    for family, parameters in (("fermat", range(1, 5)), ("mersenne", range(2, 10))):
        for parameter in parameters:
            width = 1 << parameter if family == "fermat" else parameter
            modulus = (1 << width) + (1 if family == "fermat" else -1)
            sources = (
                range(modulus)
                if modulus <= 512
                else (0, 1, 2, 3, modulus // 2, modulus - 2, modulus - 1)
            )
            for steps in (0, 1, 2, 5):
                program = build_special_power_program(family, parameter, steps)
                for source in sources:
                    folded = apply_special_power_fold(program, source)
                    assert folded == apply_special_power_reference(program, source)
                    assert folded.nonlinear_squarings == steps


def test_fold_replay_normalizes_external_sources() -> None:
    for family, parameter in (("fermat", 4), ("mersenne", 13)):
        width = 1 << parameter if family == "fermat" else parameter
        modulus = (1 << width) + (1 if family == "fermat" else -1)
        for steps in (0, 1, 4):
            program = build_special_power_program(family, parameter, steps)
            for source in (-2 * modulus - 1, -modulus, -2, -1, modulus, modulus + 1):
                assert apply_special_power_fold(program, source) == (
                    apply_special_power_reference(program, source)
                )


def test_fold_replay_matches_wide_random_residues() -> None:
    rng = Random(52)
    for family, parameter in (("fermat", 10), ("fermat", 14), ("mersenne", 9689)):
        width = 1 << parameter if family == "fermat" else parameter
        modulus = (1 << width) + (1 if family == "fermat" else -1)
        for steps in (1, 3):
            program = build_special_power_program(family, parameter, steps)
            for _ in range(16):
                source = rng.randrange(modulus)
                assert apply_special_power_fold(program, source) == (
                    apply_special_power_reference(program, source)
                )


def test_fermat_prime_domain_powered_image_rank_matches_exhaustive_map() -> None:
    for index in (2, 3):
        width = 1 << index
        modulus = (1 << width) + 1
        values = tuple(range(modulus))
        for steps in range(width + 1):
            program = build_special_power_program("fermat", index, steps)
            assert len(set(values)) == program.prime_domain_image_classes()
            values = tuple(value * value % modulus for value in values)


def test_mersenne_prime_norm_one_trace_powered_image_rank_matches_exhaustive_subgroup() -> (
    None
):
    for exponent in (5, 7):
        modulus = (1 << exponent) - 1
        generator = (2, 1)
        units: list[tuple[int, int]] = []
        value = (1, 0)
        for _ in range(1 << exponent):
            units.append(value)
            value = mersenne_norm_one_multiply(value, generator, modulus)
        assert value == (1, 0)
        assert len(set(units)) == 1 << exponent

        for steps in range(exponent + 1):
            traces = {2 * a % modulus for a, _b in units}
            program = build_special_power_program("mersenne", exponent, steps)
            assert len(traces) == program.prime_domain_image_classes()
            units = [mersenne_norm_one_multiply(unit, unit, modulus) for unit in units]


def test_primality_paths_use_monoid_but_do_not_misreport_operator_construction_as_execution() -> (
    None
):
    f4 = pepin_test(4)
    assert f4.passes
    assert f4.squarings == f4.raw_specialization_squarings == 15
    assert f4.operator_compositions < f4.raw_specialization_squarings
    assert f4.powered_image_classes == 3

    m13 = lucas_lehmer_test(13)
    assert m13.passes
    assert m13.iterations == m13.raw_specialization_squarings == 11
    assert m13.operator_compositions < m13.raw_specialization_squarings
    assert m13.powered_image_classes == 3


def test_half_angle_matches_full_pepin_reference() -> None:
    for index in range(2, 13):
        width = 1 << index
        level = width - index - 2
        modulus = (1 << width) + 1
        result = pepin_half_angle_reference(index, max_squarings=level)
        assert result.passes == (pow(3, 1 << (width - 1), modulus) == modulus - 1)
        assert result.acquisition_squarings == level
        assert result.avoided_terminal_squarings == index + 1


def test_half_angle_signed_patterns_match_independent_odd_powers() -> None:
    for width in (4, 8, 16):
        modulus = (1 << width) + 1
        generator = (1 << (width // 4)) * ((1 << (width // 2)) - 1)
        roots = {pow(generator, 2 * k + 1, modulus) for k in range(2 * width)}
        assert len(roots) == 2 * width
        assert {pow(root, 2 * width, modulus) for root in roots} == {modulus - 1}
        half_angle = private_test_attribute(special_primality, "_odd_half_angle")
        assert callable(half_angle)
        assert {value for value in range(modulus) if half_angle(value, width)} == roots


def test_half_angle_acquires_one_prefix_and_refuses_before_over_budget_work(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    calls: list[int] = []
    apply = apply_special_power_fold

    def counted(program: SpecialPowerProgram) -> SpecialPowerApplication:
        calls.append(program.steps)
        return apply(program)

    monkeypatch.setattr(special_primality, "apply_special_power_fold", counted)
    with pytest.raises(ValueError, match="acquisition squaring budget"):
        pepin_half_angle_reference(4, max_squarings=9)
    with pytest.raises(ValueError, match="acquisition squaring budget"):
        pepin_half_angle_reference(10**100, max_squarings=15)
    assert calls == []
    assert pepin_half_angle_reference(4, max_squarings=10).passes
    assert calls == [10]


def test_pepin_band_rejects_exact_sources_without_a_terminal_square() -> None:
    for index in range(5, 13):
        width = 1 << index
        modulus = (1 << width) + 1
        result = pepin_band_reference(
            index, max_squarings=width - 2, max_limb_products=2048
        )
        assert not result.passes
        assert pow(3, 1 << (width - 1), modulus) != modulus - 1
        assert result.acquisition_squarings == width - 2
        assert result.terminal_squarings == 0
        assert result.band.signed != 65535
        assert result.band.normalization_bits == 0
        assert result.band.canonical is None


@pytest.mark.parametrize(
    ("index", "band_bits", "passes"), [(4, 16, True), (5, 4, False)]
)
def test_matching_pepin_band_requires_exact_no_restart_fallback(
    index: int, band_bits: int, passes: bool, monkeypatch: pytest.MonkeyPatch
) -> None:
    calls: list[tuple[int, int | None]] = []
    apply = apply_special_power_fold

    def counted(
        program: SpecialPowerProgram, source: int | None = None
    ) -> SpecialPowerApplication:
        calls.append((program.steps, source))
        return apply(program, source)

    monkeypatch.setattr(special_primality, "apply_special_power_fold", counted)
    width = 1 << index
    level = width - 2
    modulus = (1 << width) + 1
    penultimate = pow(3, 1 << level, modulus)
    result = pepin_band_reference(
        index, max_squarings=level + 1, max_limb_products=100, band_bits=band_bits
    )
    assert result.band.signed == (1 << band_bits) - 1
    assert result.terminal_squarings == 1
    assert result.passes is passes
    assert result.passes == (penultimate * penultimate % modulus == modulus - 1)
    assert calls == [(level, None), (1, penultimate)]
    calls.clear()
    with pytest.raises(ValueError, match="requires an exact terminal square"):
        pepin_band_reference(
            index, max_squarings=level, max_limb_products=100, band_bits=band_bits
        )
    assert calls == [(level, None)]
