"""Budget the XOR witness validation before scanning its digit fields."""

from collections.abc import Callable
from fractions import Fraction
from typing import NoReturn

import pytest

from number_compiler.arithmetic.fields.certified_floor_cache import PiFloorCheck
from number_compiler.arithmetic.fields.certified_pi import PiOffset
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse.radix_window import RootSeed
from number_compiler.sequences.xor_rev8 import fixed_marker_check as module


def test_witness_budget_refuses_before_digit_scan(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    def forbidden(_digits: tuple[int, ...]) -> NoReturn:
        pytest.fail("unfunded digit scan")

    def exhausted(_units: int) -> NoReturn:
        raise BudgetExhausted("witness budget")

    monkeypatch.setattr(module, "_checked_digit_sequence", forbidden)
    witness = module.FixedMarkerWitness((1,), (1,), (2,), (1,), ((1, 1),), (3,), 0)
    with pytest.raises(BudgetExhausted, match="witness budget"):
        module.check_fixed_marker_witness(
            Fraction(8, 7),
            2,
            0,
            1,
            witness,
            max_state_bits=100,
            max_tail_digits=8,
            charge=exhausted,
        )


def _checked_bands(
    source: RootSeed | PiOffset, width: int
) -> list[tuple[int, int, module.FixedMarkerWitness]]:
    from unittest.mock import patch

    from number_compiler.sequences.xor_rev8 import fixed_marker_band as band_owner

    with patch.object(
        band_owner,
        "check_fixed_marker_witness",
        wraps=module.check_fixed_marker_witness,
    ) as checked:
        for start, count in ((0, 1), (width, 8), (-8, 8)):
            band_owner.fixed_marker_band(
                source,
                2,
                start,
                count,
                max_state_bits=4096,
                max_work=1_000_000,
                max_tail_digits=512,
                allow_native=False,
            )
    assert checked.call_count == 3

    bands: list[tuple[int, int, module.FixedMarkerWitness]] = []
    for call in checked.call_args_list:
        start, count, witness = call.args[2:5]
        assert isinstance(witness, module.FixedMarkerWitness)
        bands.append((start, count, witness))
    return bands


def _tampered_fraction(witness: module.FixedMarkerWitness) -> module.FixedMarkerWitness:
    from dataclasses import replace

    assert witness.fraction_msd
    return replace(
        witness,
        fraction_msd=((witness.fraction_msd[0] + 1) % 8, *witness.fraction_msd[1:]),
    )


@pytest.mark.parametrize("radicand", (2, 8))
def test_root_source_cache_replays_charge_and_keeps_checks_independent(
    radicand: int,
) -> None:
    from unittest.mock import patch

    from number_compiler.sequences.double_reverse.radix_window import (
        exact_root,
    )

    source = RootSeed(2, Fraction(radicand))
    witness = module.FixedMarkerWitness((), (), (), (), (), (), 0)
    original = exact_root
    with patch.object(module, "exact_root", wraps=original) as exact:
        cache = module.RootCanonicalityCheck(source, 4096)
        charges: list[list[int]] = [[], []]
        for calls in charges:
            with pytest.raises(ValueError, match="malformed"):
                module.check_fixed_marker_witness(
                    source,
                    2,
                    0,
                    1,
                    witness,
                    max_state_bits=4096,
                    max_tail_digits=512,
                    charge=calls.append,
                    _root_canonicality=cache,
                )
        assert exact.call_count == 1
        assert charges[0] == charges[1] and len(charges[0]) == 1
        with pytest.raises(ValueError, match="binding changed"):
            cache.check(RootSeed(2, Fraction(radicand)), 4096)
        with pytest.raises(ValueError, match="binding changed"):
            cache.check(source, 4095)
        with patch.object(module, "exact_root", original):
            with pytest.raises(ValueError, match="binding changed"):
                cache.check(source, 4096)
        from number_compiler.sequences.double_reverse import radix_window

        def changed_root(_value: int) -> int:
            return 0

        with patch.object(radix_window, "isqrt", changed_root):
            with pytest.raises(ValueError, match="binding changed"):
                cache.check(source, 4096)


def test_root_source_cache_never_caches_perfect_or_refused_check() -> None:
    from unittest.mock import patch

    from number_compiler.sequences.double_reverse.radix_window import (
        exact_root,
    )

    source = RootSeed(2, Fraction(4))
    original = exact_root
    with patch.object(module, "exact_root", wraps=original) as exact:
        cache = module.RootCanonicalityCheck(source, 4096)
        for _ in range(2):
            with pytest.raises(ValueError, match="canonical rational"):
                cache.check(source, 4096)
        assert exact.call_count == 2

    source = RootSeed(2, Fraction(2))
    witness = module.FixedMarkerWitness((), (), (), (), (), (), 0)
    with patch.object(module, "exact_root", wraps=original) as exact:
        cache = module.RootCanonicalityCheck(source, 4096)

        def refuse(_units: int) -> None:
            raise BudgetExhausted("source charge")

        with pytest.raises(BudgetExhausted, match="source charge"):
            module.check_fixed_marker_witness(
                source,
                2,
                0,
                1,
                witness,
                max_state_bits=4096,
                max_tail_digits=512,
                charge=refuse,
                _root_canonicality=cache,
            )
        assert exact.call_count == 0
        cache.check(source, 4096)
        assert exact.call_count == 1
        with pytest.raises(BudgetExhausted, match="source charge"):
            module.check_fixed_marker_witness(
                source,
                2,
                0,
                1,
                witness,
                max_state_bits=4096,
                max_tail_digits=512,
                charge=refuse,
                _root_canonicality=cache,
            )
        assert exact.call_count == 1


@pytest.mark.parametrize("radicand", (2, 8))
def test_root_cached_canonicality_keeps_independent_band_brackets(
    radicand: int,
) -> None:
    from unittest.mock import patch

    from number_compiler.sequences.double_reverse.radix_window import (
        exact_root,
    )

    source = RootSeed(2, Fraction(radicand))
    bands = _checked_bands(source, 1)

    def verify(
        start: int,
        count: int,
        witness: module.FixedMarkerWitness,
        cache: module.RootCanonicalityCheck | None = None,
    ) -> tuple[int | None, list[int]]:
        charges: list[int] = []
        answer = module.check_fixed_marker_witness(
            source,
            2,
            start,
            count,
            witness,
            max_state_bits=4096,
            max_tail_digits=512,
            charge=charges.append,
            _root_canonicality=cache,
        )
        return answer, charges

    observations: list[
        tuple[int, int, module.FixedMarkerWitness, tuple[int | None, list[int]]]
    ] = [(*band, verify(*band)) for band in bands]
    with patch.object(module, "exact_root", wraps=exact_root) as exact:
        cache = module.RootCanonicalityCheck(source, 4096)
        for start, count, witness, baseline in observations:
            assert verify(start, count, witness, cache) == baseline
        assert exact.call_count == 1
        changed = _tampered_fraction(observations[0][2])
        with pytest.raises(ValueError, match="root bracket mismatch"):
            verify(0, 1, changed, cache)
        assert exact.call_count == 1


def test_pi_floor_cache_binds_source_and_replays_only_successful_cost() -> None:
    from unittest.mock import patch

    from number_compiler.arithmetic.fields import certified_real
    from number_compiler.arithmetic.fields.certified_real import certified_scaled_floor

    source = PiOffset(120)
    with patch.object(
        certified_real, "certified_scaled_floor", wraps=certified_scaled_floor
    ) as issue:
        cache = PiFloorCheck(source, 4096)

        def limited(budget: int) -> Callable[[int], None]:
            def charge(units: int) -> None:
                nonlocal budget
                if units > budget:
                    raise BudgetExhausted("source charge")
                budget -= units

            return charge

        with pytest.raises(BudgetExhausted, match="source charge"):
            cache.read(source, 8, 4096, limited(1), radix=8)
        assert issue.call_count == 1
        costs: list[int] = []
        expected = cache.read(source, 8, 4096, costs.append, radix=8)
        assert issue.call_count == 2
        replay: list[int] = []
        assert cache.read(source, 8, 4096, replay.append, radix=8) == expected
        assert issue.call_count == 2 and replay == [sum(costs)]
        with pytest.raises(BudgetExhausted, match="source charge"):
            cache.read(source, 8, 4096, limited(sum(costs) - 1), radix=8)
        with pytest.raises(ValueError, match="binding changed"):
            cache.read(PiOffset(120), 8, 4096, costs.append, radix=8)
        with pytest.raises(ValueError, match="binding changed"):
            cache.read(source, 8, 4095, costs.append, radix=8)
        with pytest.raises(ValueError, match="binding changed"):
            cache.read(source, 8, 4096, costs.append, radix=10)
        with patch.object(certified_real, "pi_scaled_floor", return_value=0):
            with pytest.raises(ValueError, match="binding changed"):
                cache.read(source, 8, 4096, costs.append, radix=8)


def test_pi_floor_cache_preserves_each_checked_band_and_tamper_rejection() -> None:
    from unittest.mock import patch

    from number_compiler.arithmetic.fields import certified_real
    from number_compiler.arithmetic.fields.certified_real import certified_scaled_floor

    source = PiOffset(120)
    bands = _checked_bands(source, 3)

    def verify(
        start: int,
        count: int,
        witness: module.FixedMarkerWitness,
        cache: PiFloorCheck | None = None,
    ) -> tuple[int | None, int]:
        charges: list[int] = []
        answer = module.check_fixed_marker_witness(
            source,
            2,
            start,
            count,
            witness,
            max_state_bits=4096,
            max_tail_digits=512,
            charge=charges.append,
            _pi_floor=cache,
        )
        return answer, sum(charges)

    observations: list[
        tuple[int, int, module.FixedMarkerWitness, tuple[int | None, int]]
    ] = [(*band, verify(*band)) for band in bands]
    with pytest.raises(ValueError, match="binding changed"):
        verify(*bands[0], cache=PiFloorCheck(source, 4096, radix=10))
    with patch.object(
        certified_real, "certified_scaled_floor", wraps=certified_scaled_floor
    ) as issue:
        cache = PiFloorCheck(source, 4096)
        for start, count, witness, baseline in observations:
            assert verify(start, count, witness, cache) == baseline
        assert issue.call_count == len(
            {len(row[2].fraction_msd) for row in observations}
        )
        changed = _tampered_fraction(observations[0][2])
        with pytest.raises(ValueError, match="pi prefix mismatch"):
            verify(observations[0][0], observations[0][1], changed, cache)
