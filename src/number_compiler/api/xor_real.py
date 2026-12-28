"""Lazy exact digit observations of the two-step octal XOR real sheet."""

import os
from collections.abc import Callable
from dataclasses import dataclass, replace
from fractions import Fraction

from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.fields.certified_pi import PiOffset
from number_compiler.arithmetic.fields.certified_real import (
    AffineRoot,
    CertifiedReal,
    EOffset,
)
from number_compiler.resources.budget_exhausted import BudgetExhausted
from number_compiler.sequences.double_reverse.radix_window import RootSeed
from number_compiler.sequences.xor_rev8.fixed_marker_band import (
    FixedMarkerBand,
    fixed_marker_band,
)
from number_compiler.sequences.xor_rev8.fixed_marker_query import checked_integer_prefix
from number_compiler.sequences.xor_rev8.fixed_marker_source import (
    FixedMarkerSourceCache,
    rational_native_query_admitted,
)


@dataclass(frozen=True, slots=True)
class XorRealHighSupport:
    """A matched-carry upper bound and exact finite integer digits.

    The integer component is the sum of nonnegative-exponent digits. Its
    equality to the real floor needs a fractional digit below seven.
    """

    integer_component: int
    zero_from_exponent: int
    fractional_msd: tuple[int, ...]
    floor_value: int | None


@dataclass(frozen=True, slots=True)
class XorRealValue:
    """An exact, demand-driven sheet; integer seeds use dynamic-width terms.

    This is an oracle for checked finite digit bands, not a materialized real
    scalar or a promise to resolve every carry within the supplied budget.
    """

    source: Fraction | RootSeed | CertifiedReal
    multiplier: int
    max_steps: int = 4096
    max_state_bits: int = 4096
    max_work: int = 1_000_000
    max_tail_digits: int = 128

    def __post_init__(self) -> None:
        if type(self.source) is Fraction:
            if self.source < 0 or self.source.denominator == 1:
                raise ValueError("integer sources use the dynamic-width XOR owner")
        elif isinstance(self.source, CertifiedReal):
            pass
        elif type(self.source) is RootSeed:
            if type(self.source.radicand) is not Fraction or self.source.radicand < 0:
                raise ValueError("root source must be a nonnegative exact fraction")
            require_integer(self.source.degree, "root degree", 1, 64)
        else:
            raise TypeError(
                "XOR real source must be Fraction, RootSeed or certified real"
            )
        if type(self.multiplier) is not int or self.multiplier not in (2, 3):
            raise ValueError("octal XOR multiplier must be 2 or 3")
        require_integer(self.max_steps, "maximum steps", 0)
        require_integer(self.max_state_bits, "maximum state bits", 1)
        require_integer(self.max_work, "maximum fixed-marker work", 1)
        require_integer(self.max_tail_digits, "lower-tail digit limit", 1, 512)
        if self.max_steps < 2:
            raise BudgetExhausted("fixed-marker XOR band needs two steps")

    def band(self, start: int, count: int) -> FixedMarkerBand:
        """Read consecutive octal exponents, increasing from ``start``."""
        return fixed_marker_band(
            self.source,
            self.multiplier,
            start,
            count,
            max_state_bits=self.max_state_bits,
            max_work=self.max_work,
            max_tail_digits=self.max_tail_digits,
        )

    def digit(self, exponent: int) -> int:
        """Read one checked digit at its signed octal exponent."""
        return self.band(exponent, 1).digits[0]

    def next_rational(self) -> Fraction:
        """Issue the exact next rational source when the full period closes."""
        if type(self.source) is not Fraction:
            raise TypeError("periodic XOR continuation requires a rational source")
        from number_compiler.sequences.xor_rev8.periodic_source import periodic_fraction

        allocation = self.max_work // 2
        if allocation < 1:
            raise BudgetExhausted("periodic XOR continuation exceeds work budget")
        source_cache = FixedMarkerSourceCache(self.source, self.max_state_bits)
        fractional = periodic_fraction(
            self.source,
            self.multiplier,
            max_state_bits=self.max_state_bits,
            max_work=allocation,
            max_tail_digits=self.max_tail_digits,
            _source_cache=source_cache,
        )
        support = replace(self, max_work=self.max_work - allocation).high_support(
            _source_cache=source_cache
        )
        if (
            support.integer_component.bit_length()
            + fractional.denominator.bit_length()
            + 1
            > self.max_state_bits
        ):
            raise BudgetExhausted("periodic XOR result exceeds state budget")
        return support.integer_component + fractional

    def advance_rational(self, pairs: int) -> Fraction:
        """Compose checked two-tick returns while the original marker survives.

        Each pair reserves the same work allowance. The remaining work pays for
        exact whole-part divisions used to authenticate marker transport. An
        integer endpoint belongs to the dynamic-width owner and is returned only
        at the final pair.
        """
        require_integer(pairs, "periodic XOR pair count", 1, self.max_steps // 2)
        if type(self.source) is not Fraction:
            raise TypeError("periodic XOR continuation requires a rational source")
        if pairs == 1:
            return self.next_rational()
        allocation = self.max_work // (2 * pairs)
        if allocation < 1:
            raise BudgetExhausted("periodic XOR composition exceeds work budget")
        transport_work = self.max_work - allocation * pairs

        def marker(value: Fraction) -> int:
            nonlocal transport_work
            if (
                max(value.numerator.bit_length(), value.denominator.bit_length() + 3)
                > self.max_state_bits
            ):
                raise BudgetExhausted("periodic XOR marker exceeds state budget")
            cost = (value.numerator.bit_length() + 1) * (
                value.denominator.bit_length() + 1
            )
            if cost > transport_work:
                raise BudgetExhausted(
                    "periodic XOR marker transport exceeds work budget"
                )
            transport_work -= cost
            whole = value.numerator // value.denominator
            return (whole.bit_length() + 2) // 3

        original_width = marker(self.source)
        source = self.source
        anchor: Fraction | None = None
        anchor_step = 0
        anchor_work = 0
        completed = 0
        while completed < pairs:
            result = replace(self, source=source, max_work=allocation).next_rational()
            completed += 1
            if completed == pairs:
                return result
            if result.denominator == 1:
                raise ValueError("periodic XOR composition reached an integer endpoint")
            if marker(result) != original_width:
                raise ValueError("periodic XOR composition changed the fixed marker")
            if anchor is None:
                # Keep one exact source, not a trajectory. A return to it
                # repeats the same checked action and marker charges.
                anchor, anchor_step, anchor_work = result, completed, transport_work
            elif result == anchor:
                cycle_length = completed - anchor_step
                cycle_work = anchor_work - transport_work
                turns = (pairs - completed - 1) // cycle_length
                charge = turns * cycle_work
                if turns and charge <= transport_work:
                    transport_work -= charge
                    completed += turns * cycle_length
            source = result
        raise AssertionError("validated pair count has no action")

    def high_support(
        self,
        *,
        high_scan: int = 16,
        fractional_digits: int = 24,
        _source_cache: FixedMarkerSourceCache | None = None,
    ) -> XorRealHighSupport:
        """Certify carry synchronization and read exact integer/fraction digits."""
        require_integer(high_scan, "high carry scan", 1, 128)
        require_integer(fractional_digits, "fraction digit count", 1, 128)
        work = (self.max_work - high_scan - fractional_digits - 130) // 4
        if work < 1:
            raise BudgetExhausted("real source query exceeds work budget")
        native_query: (
            Callable[
                [object, int, int, int, int, int, int],
                tuple[int, int, tuple[int, ...], int | None] | None,
            ]
            | None
        ) = None
        if (
            type(self.source) is Fraction
            and os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_XOR_RATIONAL_QUERY") == "1"
            and rational_native_query_admitted(
                self.source,
                self.multiplier,
                high_scan,
                fractional_digits,
                self.max_state_bits,
                work,
            )
        ):
            from number_compiler.kernels import octal_word_module

            if callable(
                getattr(octal_word_module(), "xor_rational_query_action", None)
            ):
                from number_compiler.sequences.xor_rev8.fixed_marker_native_query import (
                    rational_query,
                )

                native_query = rational_query
        elif (
            type(self.source) is RootSeed
            and os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_XOR_ROOT_QUERY") == "1"
        ):
            from number_compiler.sequences.xor_rev8.fixed_marker_native_query import (
                root_query,
            )

            native_query = root_query
        elif (
            type(self.source) is AffineRoot
            and os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_XOR_ROOT_QUERY") == "1"
        ):
            from number_compiler.sequences.xor_rev8.fixed_marker_native_query import (
                affine_query,
            )

            native_query = affine_query
        elif (
            type(self.source) is EOffset
            and os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_XOR_E_QUERY") == "1"
        ):
            from number_compiler.sequences.xor_rev8.fixed_marker_native_query import (
                e_query,
            )

            native_query = e_query
        elif (
            type(self.source) is PiOffset
            and os.environ.get("NUMBER_COMPILER_EXPERIMENTAL_XOR_PI_QUERY") == "1"
        ):
            from number_compiler.sequences.xor_rev8.fixed_marker_native_query import (
                pi_query,
            )

            native_query = pi_query
        if native_query is not None:
            proposal = native_query(
                self.source,
                self.multiplier,
                high_scan,
                fractional_digits,
                self.max_state_bits,
                work,
                self.max_tail_digits,
            )
            if proposal is not None:
                return XorRealHighSupport(*proposal)
        if _source_cache is None:
            source_cache = FixedMarkerSourceCache(self.source, self.max_state_bits)
        else:
            if type(_source_cache) is not FixedMarkerSourceCache:
                raise TypeError("invalid fixed-marker source cache")
            _source_cache.validate(self.source, self.max_state_bits)
            source_cache = _source_cache

        def read(
            start: int, count: int, *, certify_high: bool = False
        ) -> FixedMarkerBand:
            return fixed_marker_band(
                self.source,
                self.multiplier,
                start,
                count,
                max_state_bits=self.max_state_bits,
                max_work=work,
                max_tail_digits=self.max_tail_digits,
                certify_high=certify_high,
                allow_native=certify_high,
                _source_cache=source_cache,
            )

        first = read(0, 1)
        first_view = source_cache.last_checked
        width = first.integer_width
        high = read(width, high_scan, certify_high=True)
        high_view = source_cache.last_checked
        limit = high.zero_from_exponent
        if limit is None:
            raise BudgetExhausted("high carries did not synchronize within the scan")
        if type(limit) is not int or not width <= limit <= width + high_scan:
            raise ValueError("high support lies outside its checked scan")
        if limit > 128:
            raise BudgetExhausted("integer digit band exceeds the observation bound")
        integer = 0
        if limit:
            digits = checked_integer_prefix(
                first_view,
                high_view,
                source=self.source,
                max_state_bits=self.max_state_bits,
                width=width,
                limit=limit,
                multiplier=self.multiplier,
                work=work,
                first_digits=first.digits,
                high_digits=high.digits,
            )
            if digits is None:
                # The one-digit view already passed the identical budget.
                digits = first.digits if limit == 1 else read(0, limit).digits
            for digit in reversed(digits):
                integer = (integer << 3) | digit
                if integer.bit_length() > self.max_state_bits:
                    raise BudgetExhausted("real integer component exceeds state budget")
        fraction = tuple(reversed(read(-fractional_digits, fractional_digits).digits))
        # One digit below seven excludes the alternate all-seven endpoint.
        floor_value = integer if any(digit < 7 for digit in fraction) else None
        return XorRealHighSupport(integer, limit, fraction, floor_value)
