"""Typed supported domains for exact radix-marked reversal."""

from __future__ import annotations

from abc import ABC, abstractmethod
from fractions import Fraction
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from number_compiler.arithmetic.fields.certified_real import CertifiedReal

from number_compiler.api.query_types import TermQuery
from number_compiler.arithmetic.contracts.family_identity import FamilyId


def radix_reverse_domain(family: FamilyId) -> tuple[int, int]:
    if type(family) is not FamilyId:
        raise TypeError("family must be a FamilyId")
    domains = {
        FamilyId.DOUBLE_REVERSE: (10, 2),
        FamilyId.FIVE_REVERSE: (10, 5),
        FamilyId.TWO_REVERSE_SIX: (6, 2),
        FamilyId.THREE_REVERSE_SIX: (6, 3),
        FamilyId.TWO_REVERSE_FOURTEEN: (14, 2),
    }
    if family not in domains:
        raise ValueError("unsupported radix-marked reversal family")
    return domains[family]


def marked_band_radix(family: FamilyId, base: int | None) -> int:
    """Resolve the source radix before admitting a marked digit window."""
    from number_compiler.arithmetic.contracts.input_validation import require_integer

    if family is FamilyId.REVERSE_ADD:
        return require_integer(10 if base is None else base, "reverse-add base", 2)
    if base is not None:
        raise ValueError("only reverse-add accepts a variable source radix")
    return radix_reverse_domain(family)[0]


def radix_reverse_digit_bits(radix: int) -> int:
    """Return the per-digit charge for an already resolved reversal radix."""
    return radix.bit_length()


class RadixReverseAPI(ABC):
    """Exact radix-marked queries sharing the compiler's integer evaluator."""

    __slots__ = ()

    @abstractmethod
    def nth(self, query: TermQuery, *, max_bits: int = 1_000_000) -> int: ...

    def nth_rational_reverse_add(
        self,
        seed: Fraction,
        ticks: int,
        base: int = 10,
        *,
        max_steps: int = 4096,
        max_state_bits: int = 4096,
    ) -> Fraction:
        """Evaluate the canonical repeating or fixed-marker reverse-add route."""
        return self._nth_rational_reverse_add(
            seed, ticks, base, max_steps, max_state_bits, allow_backward=True
        )

    def _nth_rational_reverse_add(
        self,
        seed: Fraction,
        ticks: int,
        base: int,
        max_steps: int,
        max_state_bits: int,
        *,
        allow_backward: bool,
    ) -> Fraction:
        from number_compiler.api.query_types import ReverseAddTermQuery
        from number_compiler.sequences.double_reverse.rational import (
            evaluate_rational_reverse_add,
        )

        def integer_owner(source: int, radix: int, steps: int) -> int:
            return self.nth(
                ReverseAddTermQuery(steps, seed=source, base=radix),
                max_bits=max_state_bits,
            )

        return evaluate_rational_reverse_add(
            seed,
            ticks,
            base,
            max_steps=max_steps,
            max_bits=max_state_bits,
            integer_owner=integer_owner,
            allow_backward=allow_backward,
        )

    def nth_rational_reverse(
        self,
        seed: Fraction,
        ticks: int,
        family: FamilyId,
        *,
        max_steps: int = 4096,
        max_state_bits: int = 4096,
    ) -> Fraction:
        """Evaluate an exact rational in a supported radix-marked family."""
        from number_compiler.api.query_types import (
            FiveReverseTermQuery,
            ThreeReverseSixTermQuery,
            TwoReverseFourteenTermQuery,
            TwoReverseSixTermQuery,
        )
        from number_compiler.sequences.double_reverse.rational import (
            evaluate_radix_rational,
        )

        if type(family) is not FamilyId:
            raise TypeError("family must be a FamilyId")
        if family is FamilyId.DOUBLE_REVERSE:
            return self.nth_rational_double_reverse(
                seed, ticks, max_steps=max_steps, max_state_bits=max_state_bits
            )

        radix, multiplier = radix_reverse_domain(family)

        def integer_owner(source: int, index: int, base: int, factor: int) -> int:
            if (base, factor) != (radix, multiplier):
                raise ValueError("rational marker family mismatch")
            owners: dict[
                FamilyId,
                type[FiveReverseTermQuery]
                | type[TwoReverseSixTermQuery]
                | type[ThreeReverseSixTermQuery]
                | type[TwoReverseFourteenTermQuery],
            ] = {
                FamilyId.FIVE_REVERSE: FiveReverseTermQuery,
                FamilyId.TWO_REVERSE_SIX: TwoReverseSixTermQuery,
                FamilyId.THREE_REVERSE_SIX: ThreeReverseSixTermQuery,
                FamilyId.TWO_REVERSE_FOURTEEN: TwoReverseFourteenTermQuery,
            }
            query = owners[family](
                index, seed=source, max_steps=max_steps, max_state_bits=max_state_bits
            )
            return self.nth(query, max_bits=max_state_bits)

        return evaluate_radix_rational(
            seed,
            ticks,
            radix,
            multiplier,
            max_steps=max_steps,
            max_bits=max_state_bits,
            integer_owner=integer_owner,
        )

    def rational_reverse_band(
        self,
        seed: Fraction,
        ticks: int,
        start: int,
        count: int,
        family: FamilyId,
        *,
        max_steps: int = 4096,
        max_state_bits: int = 4096,
        base: int | None = None,
    ) -> tuple[int, ...]:
        """Project the exact rational endpoint, with units at 0 and tenths at 1 in decimal."""
        from number_compiler.arithmetic.contracts.input_validation import (
            require_integer,
        )
        from number_compiler.sequences.double_reverse.rational import rational_window

        radix = marked_band_radix(family, base)
        if (
            family is not FamilyId.REVERSE_ADD
            and type(seed) is Fraction
            and seed.denominator != 1
        ):
            from number_compiler.sequences.double_reverse.rational import (
                require_radix_tick,
            )

            require_radix_tick(
                ticks,
                max_steps,
                max_state_bits,
                decimal=family is FamilyId.DOUBLE_REVERSE,
            )
        require_integer(start, "radix window start")
        require_integer(count, "radix window count", 1, 4096)
        if family is FamilyId.REVERSE_ADD:
            if (
                radix == 2
                and type(seed) is Fraction
                and type(ticks) is int
                and ticks >= 128
                and type(max_steps) is int
                and max_steps >= ticks
                and type(max_state_bits) is int
                and max_state_bits >= 1
                and start >= 1
            ):
                from number_compiler.arithmetic.fields.binary_contracting_return import (
                    contracting_binary_fraction,
                )

                fractional = contracting_binary_fraction(seed, ticks, max_state_bits)
                if fractional is not None:
                    return rational_window(fractional, radix, start, count)
            if type(ticks) is int and ticks == 2 and start >= 1:
                import os
                from math import gcd

                if (
                    os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_BACKWARD_RADIX") == "1"
                    and type(seed) is Fraction
                    and 0 < seed < 1
                    and 2 <= radix <= 36
                    and seed.denominator <= 2**31 - 1
                    and gcd(seed.denominator, radix) == 1
                    and type(max_steps) is int
                    and max_steps >= 2
                    and type(max_state_bits) is int
                    and max_state_bits >= radix.bit_length()
                    and seed.denominator.bit_length() <= max_state_bits
                    and (
                        seed.denominator <= 4097
                        or max_state_bits // radix.bit_length() <= 4096
                    )
                ):
                    from number_compiler.arithmetic.fields.backward_radix import (
                        backward_radix_action,
                    )

                    if callable(backward_radix_action()):
                        from number_compiler.sequences.reverse_add.periodic_digit import (
                            checked_two_tick_digit_band,
                        )

                        repeated = checked_two_tick_digit_band(
                            seed, radix, count, max_state_bits
                        )
                        if repeated is not None:
                            return repeated
                        from number_compiler.sequences.reverse_add.periodic_pair import (
                            checked_two_tick_periodic_band,
                        )

                        paired = checked_two_tick_periodic_band(
                            seed, radix, start, count, max_state_bits
                        )
                        if paired is not None:
                            return paired
                        from number_compiler.sequences.reverse_add.periodic_window import (
                            WindowDecline,
                            periodic_reverse_add_window,
                        )

                        intermediate = self.nth_rational_reverse_add(
                            seed,
                            1,
                            radix,
                            max_steps=max_steps,
                            max_state_bits=max_state_bits,
                        )
                        window = periodic_reverse_add_window(
                            intermediate, radix, start, count, max_state_bits
                        )
                        if isinstance(window, tuple):
                            return window
                        value = self._nth_rational_reverse_add(
                            intermediate,
                            1,
                            radix,
                            max_steps,
                            max_state_bits,
                            allow_backward=window is not WindowDecline.UNRESOLVED,
                        )
                        return rational_window(value, radix, start, count)
            if (
                type(ticks) is int
                and ticks == 1
                and type(max_steps) is int
                and max_steps >= 1
            ):
                from number_compiler.sequences.reverse_add.periodic_window import (
                    WindowDecline,
                    periodic_reverse_add_window,
                )

                window = periodic_reverse_add_window(
                    seed, radix, start, count, max_state_bits
                )
                if isinstance(window, tuple):
                    return window
                if window is WindowDecline.UNRESOLVED:
                    value = self._nth_rational_reverse_add(
                        seed,
                        ticks,
                        radix,
                        max_steps,
                        max_state_bits,
                        allow_backward=False,
                    )
                    return rational_window(value, radix, start, count)
            value = self.nth_rational_reverse_add(
                seed, ticks, radix, max_steps=max_steps, max_state_bits=max_state_bits
            )
        else:
            value = self.nth_rational_reverse(
                seed, ticks, family, max_steps=max_steps, max_state_bits=max_state_bits
            )
        return rational_window(value, radix, start, count)

    def nth_rational_double_reverse(
        self,
        seed: Fraction,
        ticks: int,
        *,
        max_steps: int = 4096,
        max_state_bits: int = 4096,
    ) -> Fraction:
        """Read an even physical tick in the original radix-marked frame.

        A terminating seed retains its initial decimal scale. A repeating
        seed uses an open infinite tail: right carry, then ordinary doubling.
        """
        from number_compiler.api.query_types import DoubleReverseTermQuery
        from number_compiler.sequences.double_reverse.rational import (
            checked_finite_marker,
            checked_finite_readout,
            finite_radix_scale,
            iterate_repeating,
            require_even_inputs,
            validate_finite_scale,
        )

        require_even_inputs(seed, ticks, max_steps, max_state_bits)
        scale = finite_radix_scale(seed, max_state_bits)
        if scale is None:
            return iterate_repeating(seed, ticks, max_state_bits)
        if not ticks:
            validate_finite_scale(seed, scale, max_state_bits)
            return seed
        source_integer = checked_finite_marker(seed, scale, max_state_bits)
        value = self.nth(
            DoubleReverseTermQuery(
                ticks,
                seed=source_integer,
                max_steps=max_steps,
                max_state_bits=max_state_bits,
            ),
            max_bits=max_state_bits,
        )
        return checked_finite_readout(value, scale)

    def sqrt_double_reverse_band(
        self,
        radicand: Fraction,
        ticks: int,
        start: int,
        count: int,
        *,
        max_steps: int = 4096,
        max_state_bits: int = 4096,
        max_work: int = 1_000_000,
    ) -> tuple[int, ...]:
        """Read an exact even-tick window for an irrational square-root seed."""
        return self.root_double_reverse_band(
            radicand,
            2,
            ticks,
            start,
            count,
            max_steps=max_steps,
            max_state_bits=max_state_bits,
            max_work=max_work,
        )

    def nth_root_double_reverse(
        self,
        radicand: Fraction,
        degree: int,
        ticks: int,
        *,
        max_steps: int = 4096,
        max_state_bits: int = 4096,
    ) -> Fraction:
        """Evaluate a rational perfect-root source at an even tick."""
        return self.nth_root_reverse(
            radicand,
            degree,
            ticks,
            FamilyId.DOUBLE_REVERSE,
            max_steps=max_steps,
            max_state_bits=max_state_bits,
        )

    def nth_root_reverse(
        self,
        radicand: Fraction,
        degree: int,
        ticks: int,
        family: FamilyId,
        *,
        max_steps: int = 4096,
        max_state_bits: int = 4096,
    ) -> Fraction:
        """Evaluate an exact perfect root through the rational family owner."""
        from number_compiler.sequences.double_reverse.radix_window import exact_root
        from number_compiler.sequences.double_reverse.rational import (
            require_even_inputs,
            require_radix_inputs,
        )

        radix_reverse_domain(family)
        if family is FamilyId.DOUBLE_REVERSE:
            require_even_inputs(radicand, ticks, max_steps, max_state_bits)
        else:
            require_radix_inputs(radicand, ticks, max_steps, max_state_bits)
        root = exact_root(radicand, degree, max_state_bits, label=family.value)
        if root is None:
            raise ValueError("irrational root requires a digit band")
        return self.nth_rational_reverse(
            root, ticks, family, max_steps=max_steps, max_state_bits=max_state_bits
        )

    def root_reverse_band(
        self,
        radicand: Fraction | CertifiedReal,
        degree: int,
        ticks: int,
        start: int,
        count: int,
        family: FamilyId,
        *,
        max_steps: int = 4096,
        max_state_bits: int = 4096,
        max_work: int = 1_000_000,
    ) -> tuple[int, ...]:
        """Read an exact irrational digit window in a supported radix family."""
        from number_compiler.sequences.double_reverse.radix_window import root_even_band

        radix, multiplier = radix_reverse_domain(family)
        return root_even_band(
            radicand,
            ticks,
            start,
            count,
            max_steps=max_steps,
            max_state_bits=max_state_bits,
            max_work=max_work,
            degree=degree,
            radix=radix,
            multiplier=multiplier,
        )

    def root_double_reverse_band(
        self,
        radicand: Fraction,
        degree: int,
        ticks: int,
        start: int,
        count: int,
        *,
        max_steps: int = 4096,
        max_state_bits: int = 4096,
        max_work: int = 1_000_000,
    ) -> tuple[int, ...]:
        """Read a window for an irrational exact nth-root source."""
        from number_compiler.sequences.double_reverse.radix_window import root_even_band

        return root_even_band(
            radicand,
            ticks,
            start,
            count,
            max_steps=max_steps,
            max_state_bits=max_state_bits,
            max_work=max_work,
            degree=degree,
        )
