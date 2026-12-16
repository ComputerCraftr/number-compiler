"""Typed command presentation and family-specific observation selections."""

from __future__ import annotations

from dataclasses import dataclass
from typing import TYPE_CHECKING, Literal, TypeAlias

from number_compiler.api.matrix_contracts import MatrixRequest
from number_compiler.api.observation_types import (
    IndexEncoding,
    IndexUnit,
    ObservationId,
    OutputFormat,
    SelectorId,
)
from number_compiler.api.observation_views import ObservationView
from number_compiler.api.query_types import (
    MAX_SPATIAL_BAND_DIGITS,
    ExecutionQuery,
    FirstPalindromeQuery,
)
from number_compiler.arithmetic.automata.hasse_phase import (
    LucasPhaseDemand,
    WidthChannel,
)
from number_compiler.arithmetic.contracts.family_identity import FamilyId
from number_compiler.arithmetic.contracts.input_validation import (
    is_exact_integer_tuple,
    require_integer,
)

if TYPE_CHECKING:
    from fractions import Fraction

    from number_compiler.api.output_schema import IndexValue


def _validate_info_names(info: tuple[ObservationId, ...]) -> None:
    if type(info) is not tuple or any(type(name) is not ObservationId for name in info):
        raise TypeError("information names must be an immutable ObservationId tuple")


def _validate_spatial_band(start: int, count: int) -> None:
    require_integer(start, "--spatial-band-start", 0)
    require_integer(count, "--spatial-band-count", 1, MAX_SPATIAL_BAND_DIGITS)


@dataclass(frozen=True, slots=True)
class IndexPresentation:
    """How an already-admitted exact index is displayed to the caller."""

    encoding: IndexEncoding = IndexEncoding.INTEGER
    exponent: int | None = None

    def __post_init__(self) -> None:
        if self.encoding is IndexEncoding.INTEGER:
            if self.exponent is not None:
                raise ValueError("integer index presentation has no exponent")
        elif self.encoding is IndexEncoding.POWER10:
            if type(self.exponent) is not int or self.exponent < 0:
                raise ValueError(
                    "power10 index presentation needs a nonnegative exponent"
                )
        else:
            raise ValueError("unsupported compact index encoding")

    def value(self, index: int) -> IndexValue:
        if self.encoding is IndexEncoding.INTEGER:
            return index
        if self.exponent is None:
            raise AssertionError("validated power10 presentation lost its exponent")
        return {"encoding": "power10", "exponent": self.exponent}


@dataclass(frozen=True, slots=True)
class PresentationOptions:
    index: IndexPresentation = IndexPresentation()
    format: OutputFormat = OutputFormat.VALUE
    output_base: int = 10
    max_output_bits: int = 1_000_000
    no_value: bool = False

    def __post_init__(self) -> None:
        if type(self.index) is not IndexPresentation:
            raise TypeError("index presentation must be an IndexPresentation")
        if type(self.format) is not OutputFormat:
            raise ValueError("--format: unsupported output format")
        if type(self.output_base) is not int or not 2 <= self.output_base <= 36:
            raise ValueError("--output-base must be an integer from 2 through 36")
        if type(self.max_output_bits) is not int or self.max_output_bits < 1:
            raise ValueError("--max-output-bits must be a positive integer")
        if type(self.no_value) is not bool:
            raise TypeError("no_value must be a boolean")


@dataclass(frozen=True, slots=True)
class NoObservations:
    info: tuple[ObservationId, ...] = ()

    def __post_init__(self) -> None:
        _validate_info_names(self.info)


def _validate_reversal_phase(required: int, forbidden: int, channel: str) -> None:
    if type(required) is not int or type(forbidden) is not int or required or forbidden:
        LucasPhaseDemand(0, required, forbidden)
    if channel not in (WidthChannel.WIDTH, "harmonic"):
        WidthChannel(channel)


@dataclass(frozen=True, slots=True)
class ReverseAddObservationOptions:
    info: tuple[ObservationId, ...] = ()
    width: int = 2
    max_digits: int = 4096
    modulus: int | None = None
    pair_bank_position: int = 0
    bank_morphism_count: int = 16
    grammar_period: int = 2
    quotient_only: bool = False
    dyadic_bits: int = 18
    hasse_mask: int = 0
    cartier_forbidden: int = 0
    hasse_channel: str = "width"

    def __post_init__(self) -> None:
        _validate_info_names(self.info)
        _validate_reversal_phase(
            self.hasse_mask, self.cartier_forbidden, self.hasse_channel
        )
        require_integer(self.dyadic_bits, "--arithmetic-dyadic-bits", 1, 128)
        if type(self.quotient_only) is not bool:
            raise TypeError("quotient_only must be a boolean")
        require_integer(self.pair_bank_position, "--spatial-pair-bank-position", 0)
        require_integer(self.bank_morphism_count, "--spatial-bank-morphism-count", 1)
        require_integer(self.grammar_period, "--temporal-grammar-period", 1)
        if self.grammar_period > 32:
            raise ValueError("reverse/add bank period must be in 1..32")
        require_integer(self.max_digits, "--max-digits", 1)
        require_integer(self.width, "--width", 1)
        if self.modulus is not None:
            require_integer(self.modulus, "--modulus", 2)
            if self.modulus.bit_length() > 4096:
                raise ValueError("temporal-matrix modulus exceeds bit budget")
        width_limit = (
            self.max_digits if ObservationId.SPATIAL_MIRROR in self.info else 256
        )
        if self.width > width_limit:
            raise ValueError("mirror sheet exceeds digit budget or width limit")


def _validate_decimal_reverse_observations(
    options: DoubleReverseObservationOptions | FiveReverseObservationOptions,
) -> None:
    _validate_info_names(options.info)
    _validate_spatial_band(options.spatial_band_start, options.spatial_band_count)
    _validate_reversal_phase(
        options.hasse_mask, options.cartier_forbidden, options.hasse_channel
    )
    require_integer(options.dyadic_bits, "--arithmetic-dyadic-bits", 1, 128)


@dataclass(frozen=True, slots=True)
class DoubleReverseObservationOptions:
    info: tuple[ObservationId, ...] = ()
    modulus: int | None = None
    stencil_position: int = 0
    pair_bank_position: int = 0
    bank_morphism_count: int = 16
    grammar_position: int = 0
    grammar_period: int = 2
    radix_places: int = 8
    walsh_start: int = 0
    open_ring_lookback: int = 8
    period_samples: int = 0
    defect_digits: int = 0
    period_stride: int = 1
    period_depth: int = 2
    period_max_lag: int = 16
    period_drivers: bool = False
    prefix_horizon: int = 128
    dyadic_bits: int = 18
    hasse_mask: int = 0
    cartier_forbidden: int = 0
    hasse_channel: str = "width"
    spatial_band_start: int = 0
    spatial_band_count: int = 1

    def __post_init__(self) -> None:
        _validate_decimal_reverse_observations(self)
        require_integer(self.prefix_horizon, "--temporal-prefix-horizon", 1, 512)
        require_integer(self.period_samples, "--temporal-period-samples", 0, 128)
        require_integer(self.defect_digits, "--temporal-defect-digits", 0, 96)
        require_integer(self.period_stride, "--temporal-period-stride", 1, 4096)
        require_integer(self.period_depth, "--temporal-period-depth", 0, 8)
        require_integer(self.period_max_lag, "--temporal-period-max-lag", 1, 128)
        if type(self.period_drivers) is not bool:
            raise TypeError("temporal period driver demand must be Boolean")
        if self.period_samples * (2 * self.period_depth + 1) > 2048:
            raise ValueError("temporal center period sample budget exceeded")
        require_integer(self.open_ring_lookback, "--temporal-open-ring-lookback", 1)
        if self.open_ring_lookback > 160:
            raise ValueError("birth layer lookback exceeds 160 F-steps")
        if (
            self.open_ring_lookback > 32
            and ObservationId.TEMPORAL_OPEN_RING in self.info
        ):
            raise ValueError("open ring lookback exceeds 32 F-steps")
        require_integer(self.stencil_position, "--spatial-stencil-position", 0)
        require_integer(self.pair_bank_position, "--spatial-pair-bank-position", 0)
        require_integer(self.bank_morphism_count, "--spatial-bank-morphism-count", 1)
        require_integer(self.grammar_position, "--temporal-grammar-position", 0)
        require_integer(self.grammar_period, "--temporal-grammar-period", 1)
        require_integer(self.radix_places, "--arithmetic-radix-places", 1)
        require_integer(self.walsh_start, "--temporal-walsh-start", 0)
        if self.radix_places > 256:
            raise ValueError("radix projection exceeds 256 places")
        supplied_return = (
            ObservationId.TEMPORAL_GRAMMAR in self.info
            and ObservationId.TEMPORAL_RADIX_WALSH not in self.info
            and ObservationId.SPATIAL_BANK_MORPHISM not in self.info
        )
        if self.grammar_period > (128 if supplied_return else 8):
            raise ValueError(
                "temporal bank period exceeds the selected observation limit"
            )
        if self.modulus is not None:
            require_integer(self.modulus, "--modulus", 1)
            if self.modulus.bit_length() > 4096:
                raise ValueError("closed-form modulus exceeds bit budget")


@dataclass(frozen=True, slots=True)
class FiveReverseObservationOptions:
    info: tuple[ObservationId, ...] = ()
    modulus: int = 45
    arithmetic_modular_places: int = 2
    temporal_closed_form_places: int = 32
    temporal_closed_form_digits: int = 0
    dyadic_bits: int = 18
    hasse_mask: int = 0
    cartier_forbidden: int = 0
    hasse_channel: str = "width"
    spatial_band_start: int = 0
    spatial_band_count: int = 1

    def __post_init__(self) -> None:
        _validate_decimal_reverse_observations(self)
        require_integer(self.modulus, "--modulus", 1, 45)
        if 45 % self.modulus:
            raise ValueError("5rev10 modular observation requires a divisor of 45")
        require_integer(
            self.arithmetic_modular_places, "--arithmetic-modular-places", 1, 128
        )
        require_integer(
            self.temporal_closed_form_places, "--temporal-closed-form-places", 1, 128
        )
        require_integer(
            self.temporal_closed_form_digits, "--temporal-closed-form-digits", 0, 128
        )


def _validate_normalized_residue(steps: int, bits: int) -> None:
    require_integer(steps, "--arithmetic-normalized-steps", 0)
    require_integer(bits, "--arithmetic-normalized-bits", 1, 4096)
    if steps.bit_length() > 4097:
        raise ValueError("normalized steps exceed the 4097-bit coordinate budget")


@dataclass(frozen=True, slots=True)
class CollatzTermObservationOptions:
    info: tuple[ObservationId, ...] = ()
    accumulator_modulus: int = 257
    innovation_modulus: int = 257
    clock_max_events: int = 4096
    clock_max_digits: int = 4096
    carry_bellman_cuts: tuple[int, ...] = (1,)
    carry_bellman_horizon: int = 1
    carry_hermite_demands: tuple[int, ...] = (1, 1)
    carry_hermite_start: int = 1
    carry_hermite_stride_log: int = 1
    carry_hermite_levels: int = 0
    carry_hermite_order: int = 0
    carry_hermite_sigma: int = 1
    normalized_steps: int = 0
    normalized_bits: int = 32

    def __post_init__(self) -> None:
        _validate_info_names(self.info)
        if ObservationId.ARITHMETIC_NORMALIZED_RESIDUE in self.info:
            _validate_normalized_residue(self.normalized_steps, self.normalized_bits)
        if ObservationId.TEMPORAL_CARRY_HERMITE in self.info:
            from number_compiler.arithmetic.fields.dyadic_unit_phase import (
                MAX_DYADIC_PHASE_PRECISION,
            )

            demands = self.carry_hermite_demands
            if (
                not is_exact_integer_tuple(demands)
                or len(demands) < 2
                or len(demands) % 2
                or any(p not in range(8) for p in demands[::2])
                or any(not 0 <= c < MAX_DYADIC_PHASE_PRECISION for c in demands[1::2])
            ):
                raise ValueError("carry Hermite requires port,cut pairs")
            require_integer(self.carry_hermite_start, "--temporal-hermite-start", 1)
            require_integer(
                self.carry_hermite_stride_log, "--temporal-hermite-stride-log", 1
            )
            require_integer(self.carry_hermite_levels, "--temporal-hermite-levels", 0)
            require_integer(self.carry_hermite_order, "--temporal-hermite-order", 0)
            if type(
                self.carry_hermite_sigma
            ) is not int or self.carry_hermite_sigma not in (-1, 1):
                raise ValueError("carry Hermite sigma must be -1 or 1")
        if ObservationId.TEMPORAL_CARRY_BELLMAN in self.info:
            require_integer(
                self.carry_bellman_horizon, "--temporal-bellman-horizon", 0, 4096
            )
            if (
                not is_exact_integer_tuple(self.carry_bellman_cuts)
                or not 1 <= len(self.carry_bellman_cuts) <= 16
                or any(not 1 <= cut <= 4095 for cut in self.carry_bellman_cuts)
            ):
                raise ValueError("carry Bellman requires 1..16 binary cuts in 1..4095")
        accumulator_modulus = require_integer(
            self.accumulator_modulus, "--temporal-accumulator-modulus", 2
        )
        innovation_modulus = require_integer(
            self.innovation_modulus, "--temporal-innovation-borrow-modulus", 2
        )
        if (
            max(accumulator_modulus.bit_length(), innovation_modulus.bit_length())
            > 4096
        ):
            raise ValueError("coefficient modulus exceeds bit budget")
        require_integer(self.clock_max_events, "--temporal-clock-max-events", 0)
        require_integer(self.clock_max_digits, "--temporal-clock-max-digits", 1)
        if ObservationId.TEMPORAL_INNOVATION_BORROW in self.info and (
            type(self.innovation_modulus) is not int
            or not 3 <= self.innovation_modulus <= 4096
            or self.innovation_modulus % 2 == 0
        ):
            raise ValueError("innovation-borrow requires an odd modulus in [3, 4096]")
        if ObservationId.TEMPORAL_CLOCK in self.info:
            require_integer(self.clock_max_events, "--temporal-clock-max-events", 0)
            require_integer(self.clock_max_digits, "--temporal-clock-max-digits", 1)


@dataclass(frozen=True, slots=True)
class CollatzEventObservationOptions:
    info: tuple[ObservationId, ...] = ()
    modulus: int = 257
    twisted_width: int = 2
    twisted_sign: int = -1
    hasse_order: int = 2
    precision: int = 8
    target: int = 0
    s_weight: int = 1
    z_weight: int = 1

    def __post_init__(self) -> None:
        _validate_info_names(self.info)
        modulus = require_integer(self.modulus, "--modulus", 1)
        if modulus.bit_length() > 4096:
            raise ValueError("coefficient modulus exceeds bit budget")
        require_integer(self.twisted_width, "--arithmetic-twisted-width", 1, 256)
        require_integer(self.hasse_order, "--arithmetic-hasse-order", 1, 8)
        require_integer(self.precision, "--precision", 0, 4096)
        require_integer(self.twisted_sign, "--arithmetic-twisted-sign")
        if self.twisted_sign not in (-1, 1):
            raise ValueError("cylinder sign must be -1 or +1")
        require_integer(self.target, "--target")
        require_integer(self.s_weight, "--s-weight")
        require_integer(self.z_weight, "--z-weight")


@dataclass(frozen=True, slots=True)
class AntihydraObservationOptions:
    info: tuple[ObservationId, ...] = ()
    modulus: int = 257
    width: int = 2
    sign: int = -1
    precision: int = 8
    time_width: int = 2
    time_sign: int = 1
    max_observer_terms: int = 1_000_000
    safety_horizon: int | None = None
    fractional_tail: Fraction | None = None
    temporal_macro_copies: int | None = None
    continued_fraction_face_sums: tuple[int, ...] | None = None
    continued_fraction_band: tuple[int, ...] | None = None
    continued_fraction_temporal_band: tuple[int, ...] | None = None
    continued_fraction_defect: tuple[int, ...] | None = None
    continued_fraction_exact_count: tuple[int, ...] | None = None
    continued_fraction_complete_rows: int | None = None
    continued_fraction_covector: tuple[int, ...] | None = None
    continued_fraction_polynomial: tuple[int, ...] | None = None
    continued_fraction_rotor: tuple[int, ...] | None = None
    continued_fraction_max_coefficients: int | None = None
    physical_certificate: str | None = None
    gain_order: int = 0
    gain_bits: int = 32
    gain_coordinate: str = "total"
    gain_max_work: int = 1_000_000
    normalized_steps: int = 0
    normalized_bits: int = 32
    seed_bits: int | None = None
    exit_limit: int = 190
    suffix_width: int = 7
    suffix_split: int = 1
    borrow_cut: int = 0
    borrow_width: int = 1

    def __post_init__(self) -> None:
        _validate_info_names(self.info)
        if ObservationId.ARITHMETIC_NORMALIZED_RESIDUE in self.info:
            _validate_normalized_residue(self.normalized_steps, self.normalized_bits)
        if (
            ObservationId.SAFETY_SEED_RANGE in self.info
            or ObservationId.SAFETY_SEED_EXCLUSION in self.info
            or ObservationId.SAFETY_SEED_COUNT in self.info
        ):
            require_integer(self.seed_bits, "--seed-bits", 1, 4096)
            require_integer(
                self.max_observer_terms, "--max-observer-terms", 1, 1_000_000
            )
        if ObservationId.ARITHMETIC_RAW_SUFFIX in self.info:
            require_integer(self.suffix_width, "--suffix-width", 7, 128)
            require_integer(
                self.suffix_split, "--suffix-split", 1, self.suffix_width - 1
            )
            require_integer(
                self.max_observer_terms, "--max-observer-terms", 1, 1_000_000
            )
        if ObservationId.ARITHMETIC_BORROW_SPAN in self.info:
            require_integer(self.borrow_cut, "--borrow-cut", 0, 4096)
            require_integer(self.borrow_width, "--borrow-width", 1, 2048)
            if self.borrow_cut + 2 * self.borrow_width > 4096:
                raise ValueError("borrow outlet exceeds 4096-bit precision")
        if ObservationId.ARITHMETIC_GAIN_HASSE in self.info:
            require_integer(self.gain_order, "--arithmetic-gain-order", 0)
            require_integer(self.gain_bits, "--arithmetic-gain-bits", 1)
            require_integer(
                self.gain_max_work, "--arithmetic-gain-max-work", 0, 1_000_000
            )
            if self.gain_coordinate not in ("total", "excess"):
                raise ValueError("--arithmetic-gain-coordinate must be total or excess")
        path = self.physical_certificate
        if path is not None:
            if type(path) is not str or not path or "\0" in path:
                raise ValueError(
                    "physical certificate path must be a nonempty pathname"
                )
            if ObservationId.SAFETY_CERTIFICATE not in self.info:
                raise ValueError(
                    "--physical-certificate requires --info safety.certificate"
                )
        modulus = require_integer(self.modulus, "--modulus", 2)
        if modulus.bit_length() > 4096:
            raise ValueError("coefficient modulus exceeds bit budget")
        require_integer(
            self.width,
            "--spatial-width",
            0 if ObservationId.TEMPORAL_DIAGONAL_CARRY in self.info else 1,
            256,
        )
        if self.width == 0 and {
            ObservationId.ARITHMETIC_TWISTED,
            ObservationId.SPATIAL_TAPE,
            ObservationId.TEMPORAL_SPACETIME,
            ObservationId.ARITHMETIC_HASSE,
            ObservationId.ARITHMETIC_FACTOR,
        }.intersection(self.info):
            raise ValueError("full spatial width is only supported by diagonal carry")
        require_integer(self.sign, "--sign")
        require_integer(self.precision, "--precision", 0, 4096)
        require_integer(self.time_width, "--time-width", 1, 256)
        require_integer(self.time_sign, "--time-sign")
        require_integer(self.max_observer_terms, "--max-observer-terms", 0)
        if self.sign not in (-1, 1) or self.time_sign not in (-1, 1):
            raise ValueError("cylinder signs must be -1 or +1")
        if {
            ObservationId.ARITHMETIC_HENSEL,
            ObservationId.ARITHMETIC_MAHLER,
        }.intersection(self.info) and self.precision == 0:
            raise ValueError("--precision must be positive for Hensel/Mahler observers")
        if ObservationId.ARITHMETIC_HASSE in self.info and self.width > 8:
            raise ValueError("Hasse order must be from 1 through 8")
        if ObservationId.TEMPORAL_SPACETIME in self.info:
            if self.width > 64 or self.time_width > 64:
                raise ValueError("spacetime widths must be from 1 through 64")
            require_integer(self.max_observer_terms, "--max-observer-terms", 1)
        if (
            ObservationId.ARITHMETIC_FACTOR in self.info
            and pow(2, self.width, modulus) != self.sign % modulus
        ):
            raise ValueError("factor target is incompatible with the tape cylinder")

    def validate_mahler_views(self, views: tuple[ObservationView, ...]) -> None:
        finite = ObservationView.FINITE_SAFETY in views
        graph = bool(
            {ObservationView.GRAPH_ACTION, ObservationView.GRAPH_PATH}.intersection(
                views
            )
        )
        fraction = self.fractional_tail
        if finite or graph:
            from fractions import Fraction

            if type(fraction) is not Fraction or not 0 <= fraction < 1:
                raise ValueError("a fractional tail in [0, 1) is required")
            fraction_limit = 4096
            if graph and not finite and ObservationView.GRAPH_PATH not in views:
                fraction_limit = min(65_536, max(4096, self.max_observer_terms))
            if (
                max(fraction.numerator.bit_length(), fraction.denominator.bit_length())
                > fraction_limit
            ):
                raise ValueError("fractional tail exceeds its precision budget")
        elif fraction is not None:
            raise ValueError("--fractional-tail requires finite-safety or a graph view")
        if graph:
            maximum: int | None = None
            if ObservationView.GRAPH_PATH in views:
                from number_compiler.sequences.antihydra.mahler_powered_graph import (
                    MAX_GRAPH_PATH_COPIES,
                )

                maximum = MAX_GRAPH_PATH_COPIES
            require_integer(
                self.temporal_macro_copies, "--temporal-macro-copies", 1, maximum
            )
        elif self.temporal_macro_copies is not None:
            raise ValueError("--temporal-macro-copies requires a graph view")

        band = self.continued_fraction_band
        temporal_band = self.continued_fraction_temporal_band
        continued_fraction = ObservationId.ARITHMETIC_CONTINUED_FRACTION in self.info
        complete = self.continued_fraction_complete_rows
        form = self.continued_fraction_covector
        polynomial = self.continued_fraction_polynomial
        face = self.continued_fraction_defect
        exact = self.continued_fraction_exact_count
        selected = face if face is not None else exact
        sums = self.continued_fraction_face_sums
        if sums is not None:
            if (
                not continued_fraction
                or finite
                or graph
                or any(
                    v is not None
                    for v in (
                        selected,
                        form,
                        polynomial,
                        complete,
                        band,
                        temporal_band,
                        self.continued_fraction_rotor,
                    )
                )
                or not is_exact_integer_tuple(sums)
                or len(sums) != 4
                or self.modulus != 65537
            ):
                raise ValueError(
                    "expected isolated pow5 face sums N,K,S,FACE with --modulus 65537"
                )
            seed, k, s, target = sums
            require_integer(k, "pow5 suffix width", 3, 52)
            require_integer(seed, "pow5 exponent", k, (1 << 4096) - 1)
            require_integer(s, "pow5 stride parameter", 2, k - 1)
            require_integer(target, "pow5 face", 0, 25)
            require_integer(
                self.max_observer_terms, "--max-observer-terms", 0, 1_000_000
            )
        if selected is not None:
            if (
                not continued_fraction
                or finite
                or graph
                or (face is not None and exact is not None)
                or any(
                    v is not None
                    for v in (
                        form,
                        polynomial,
                        complete,
                        band,
                        temporal_band,
                        self.continued_fraction_rotor,
                    )
                )
                or not is_exact_integer_tuple(selected)
                or len(selected) != 8
            ):
                raise ValueError(
                    "expected one projective demand N,CUT,WIDTH,ROW0,ROW1,FREE,FIXED,SECTOR"
                )
            n, depth, span, left, right, free, fixed, sector = selected
            if not (
                4 <= depth <= 4096
                and depth <= n
                and 1 <= span <= depth
                and 0 <= left <= right
                and 0 <= sector <= 5
                and min(free, fixed) >= 0
                and not free & fixed
                and (free | fixed).bit_length() <= depth - 3
                and max(n, right).bit_length() <= 4096
            ):
                raise ValueError("invalid settled projective coordinates or mask")
            require_integer(
                self.max_observer_terms, "--max-observer-terms", 0, 1_000_000
            )
        for vector in (form, polynomial):
            if vector is not None and (
                not is_exact_integer_tuple(vector)
                or not 1 <= len(vector) <= 9
                or any(c.bit_length() > 128 for c in vector)
            ):
                raise ValueError(
                    "CF forms require degree 0..8 and 128-bit coefficients"
                )
        if polynomial is not None and (
            not continued_fraction
            or len(polynomial) < 2
            or not polynomial[-1]
            or temporal_band is not None
            or band is not None
            or finite
            or graph
        ):
            raise ValueError(
                "real CF exclusion requires one positive-degree polynomial without a band"
            )
        if complete is not None:
            require_integer(complete, "complete CF rows", 0)
            if (
                complete.bit_length() > 4096
                or (form is None and self.modulus not in (5, 25))
                or not continued_fraction
                or band is not None
                or temporal_band is not None
                or polynomial is not None
                or finite
                or graph
            ):
                raise ValueError(
                    "complete CF rows require a 4096-bit extent and modulus 5 or 25 without a covector"
                )
        if form is not None:
            if (
                temporal_band is None and complete is None
            ) or self.continued_fraction_rotor is not None:
                raise ValueError(
                    "a CF covector requires a temporal band or complete rows without a rotor"
                )
            from number_compiler.arithmetic.fields.covector_power import five_grade

            five_grade(self.modulus)
        if temporal_band is not None:
            if not continued_fraction:
                raise ValueError(
                    "--continued-fraction-temporal-band requires arithmetic.continued-fraction"
                )
            if band is not None or finite or graph:
                raise ValueError(
                    "temporal CF band cannot be combined with another Mahler view"
                )
            if not is_exact_integer_tuple(temporal_band) or len(temporal_band) != 4:
                raise ValueError("temporal CF band requires N,CUT,WIDTH,ROWS")
            exponent, cut, width, rows = temporal_band
            if not (
                (1 if form is not None else 4) <= cut <= 18
                and 1 <= width <= cut
                and exponent >= cut
                and rows >= 0
            ):
                raise ValueError("temporal CF band exceeds its coordinate limits")
            if max(exponent.bit_length(), rows.bit_length()) > 4096:
                raise ValueError("temporal CF coordinates exceed the bit budget")
            if form is None and self.modulus not in (5, 25):
                raise ValueError("temporal CF band requires --modulus 5 or 25")
        rotor = self.continued_fraction_rotor
        if rotor is not None:
            if temporal_band is None:
                raise ValueError("--continued-fraction-rotor requires a temporal band")
            from number_compiler.sequences.antihydra.mahler_cf_rational_rotor import (
                validate_rotor,
            )

            _, outer_cut, outer_width, rows = temporal_band
            validate_rotor(rotor, outer_cut, outer_width, rows)
        cylinder = (
            continued_fraction
            and sums is None
            and band is None
            and temporal_band is None
            and polynomial is None
            and selected is None
            and complete is None
        )
        if finite or cylinder:
            require_integer(self.safety_horizon, "--safety-horizon", 0, 4096)
        elif self.safety_horizon is not None:
            raise ValueError("--safety-horizon requires finite-safety or a CF cylinder")
        coefficient_limit = self.continued_fraction_max_coefficients
        if coefficient_limit is not None:
            if not cylinder and polynomial is None:
                raise ValueError(
                    "--continued-fraction-max-coefficients requires a CF cylinder or polynomial"
                )
            require_integer(
                coefficient_limit, "--continued-fraction-max-coefficients", 1, 100000
            )
        if continued_fraction and band is not None:
            if not is_exact_integer_tuple(band) or len(band) != 4:
                raise ValueError(
                    "arithmetic.continued-fraction requires a band N,CUT,WIDTH,ROWS"
                )
            from number_compiler.sequences.antihydra.mahler_continued_fraction import (
                validate_band_coordinates,
            )

            validate_band_coordinates(*band)
        elif band is not None:
            raise ValueError(
                "--continued-fraction-band requires arithmetic.continued-fraction"
            )


@dataclass(frozen=True, slots=True)
class CommaObservationOptions:
    info: tuple[ObservationId, ...] = ()

    def __post_init__(self) -> None:
        _validate_info_names(self.info)


@dataclass(frozen=True, slots=True)
class PrimeObservationOptions:
    info: tuple[ObservationId, ...] = ()
    prime_hex_carry_mode: Literal[
        "auto", "literal", "paired", "paired-native", "paired-window"
    ] = "auto"

    def __post_init__(self) -> None:
        _validate_info_names(self.info)
        if self.prime_hex_carry_mode not in (
            "auto",
            "literal",
            "paired",
            "paired-native",
            "paired-window",
        ):
            raise ValueError("invalid prime hexadecimal carry mode")


@dataclass(frozen=True, slots=True)
class SpecialObservationOptions:
    info: tuple[ObservationId, ...] = ()
    defect: int | None = None
    max_digits: int = 4096
    max_candidate_bits: int = 1_000_000
    max_factor_products: int = 4096
    ordered_carry_windows: bool = False
    factor_quotient_band: tuple[int, ...] | None = None

    def __post_init__(self) -> None:
        _validate_info_names(self.info)
        if self.defect is not None:
            require_integer(self.defect, "--defect", 0)
        require_integer(self.max_digits, "--max-digits", 1)
        require_integer(self.max_candidate_bits, "--max-candidate-bits", 1)
        require_integer(self.max_factor_products, "--max-factor-products", 1)
        if type(self.ordered_carry_windows) is not bool:
            raise TypeError("ordered carry windows demand must be Boolean")
        band = self.factor_quotient_band
        if band is not None:
            if type(band) is not tuple or not 2 <= len(band) <= 9:
                raise ValueError(
                    "--factor-quotient-band requires one or more START,COUNT pairs, optionally preceded by COMPONENT"
                )
            if ObservationId.NUMBER_THEORY_FACTOR not in self.info:
                raise ValueError(
                    "--factor-quotient-band requires --info number-theory.factor"
                )
            if len(band) % 2:
                require_integer(band[0], "quotient source component", 0)
            pairs = band[1:] if len(band) % 2 else band
            for start, count in zip(pairs[::2], pairs[1::2], strict=True):
                require_integer(start, "quotient band start", 0)
                require_integer(count, "quotient band length", 1, 64)


@dataclass(frozen=True, slots=True)
class XorRev8ObservationOptions:
    info: tuple[ObservationId, ...] = ()
    spatial_band_start: int = 0
    spatial_band_count: int = 1

    def __post_init__(self) -> None:
        _validate_info_names(self.info)
        _validate_spatial_band(self.spatial_band_start, self.spatial_band_count)


ObservationOptions: TypeAlias = (
    NoObservations
    | ReverseAddObservationOptions
    | DoubleReverseObservationOptions
    | FiveReverseObservationOptions
    | XorRev8ObservationOptions
    | CollatzTermObservationOptions
    | CollatzEventObservationOptions
    | AntihydraObservationOptions
    | CommaObservationOptions
    | PrimeObservationOptions
    | SpecialObservationOptions
)


@dataclass(frozen=True, slots=True)
class QueryRequest:
    """Typed execution, presentation, and explicitly demanded observations."""

    execution: ExecutionQuery
    presentation: PresentationOptions = PresentationOptions()
    observations: ObservationOptions = NoObservations()
    max_index_bits: int = 1_000_000
    matrix: MatrixRequest | None = None
    views: tuple[ObservationView, ...] = ()
    public_name: str | None = None

    def __post_init__(self) -> None:
        if type(self.presentation) is not PresentationOptions:
            raise TypeError("presentation must be PresentationOptions")
        if type(self.max_index_bits) is not int or self.max_index_bits < 1:
            raise ValueError("maximum index bits must be a positive integer")
        family = getattr(self.execution, "family", None)
        selector = getattr(self.execution, "selector", None)
        if type(family) is not FamilyId or type(selector) is not SelectorId:
            raise TypeError("execution must carry registered family and selector ids")
        from number_compiler.api.family_registry import family_spec

        spec = family_spec(family)
        expected_query = {
            SelectorId.FIRST_PALINDROME: FirstPalindromeQuery
            if spec.palindrome_search
            else None,
            SelectorId.NTH: spec.query_type,
            SelectorId.EVENTS: spec.event_query_type,
        }.get(selector)
        if expected_query is None or type(self.execution) is not expected_query:
            raise TypeError("execution must match its registered exact query type")
        if type(self.index) is not int or self.index < 0:
            raise TypeError("execution index must be a nonnegative integer")
        if self.index.bit_length() > self.max_index_bits:
            raise ValueError("index exceeds --max-index-bits")
        if (
            self.presentation.index.encoding is IndexEncoding.POWER10
            and not _matches_power10(
                self.index, self.presentation.index.exponent, self.max_index_bits
            )
        ):
            raise ValueError(
                "--nth-power10 presentation does not match execution index"
            )
        if type(self.observations) is NoObservations:
            if self.observations.info:
                raise ValueError("no-observation options cannot name information")
        else:
            binding = (
                spec.event_observation
                if selector is SelectorId.EVENTS
                else spec.term_observation
            )
            if selector is SelectorId.FIRST_PALINDROME or binding is None:
                raise ValueError("execution selector does not accept observations")
            if type(self.observations) is not binding.options_type:
                raise TypeError("observations must match the registered option type")
            if type(self.observations.info) is not tuple or any(
                type(name) is not ObservationId for name in self.observations.info
            ):
                raise TypeError(
                    "observation names must be an immutable ObservationId tuple"
                )
            supported_info = (
                spec.event_info if selector is SelectorId.EVENTS else spec.nth_info
            )
            if set(self.observations.info) - set(supported_info):
                raise ValueError(
                    "requested information is unavailable for this selector"
                )
            spec.validate_observation_request(self.execution, self.observations)
        if type(self.views) is not tuple:
            raise TypeError("observation views must be an immutable tuple")
        object.__setattr__(
            self,
            "views",
            spec.selected_views(selector, self.observations.info, self.views),
        )
        if isinstance(self.observations, ReverseAddObservationOptions):
            from number_compiler.api.query_types import ReverseAddTermQuery

            if self.observations.quotient_only and (
                not isinstance(self.execution, ReverseAddTermQuery)
                or self.execution.base != 10
                or not self.presentation.no_value
                or self.presentation.output_base != 10
                or self.observations.info != (ObservationId.ARITHMETIC_MODULAR,)
                or self.views != (ObservationView.RESIDUE,)
            ):
                raise ValueError(
                    "--quotient-only requires the decimal residue view with --no-value"
                )
            if isinstance(self.execution, ReverseAddTermQuery):
                if ObservationView.RESIDUE in self.views and self.execution.base != 10:
                    raise ValueError("temporal residue99 requires decimal base")
                if ObservationView.DYADIC in self.views and self.execution.base != 10:
                    raise ValueError("reverse/add dyadic residue requires decimal base")
                if (
                    ObservationView.ENDPOINT_RESIDUE in self.views
                    and self.execution.base not in (2, 3)
                ):
                    raise ValueError(
                        "reverse/add modular endpoint requires base 2 or 3"
                    )
        if isinstance(self.observations, AntihydraObservationOptions):
            self.observations.validate_mahler_views(self.views)
        if {
            ObservationId.TEMPORAL_MATRIX,
            ObservationId.TEMPORAL_MATRIX_TRACE,
        }.intersection(self.observations.info):
            if spec.matrix is None or self.matrix is None:
                raise ValueError("temporal.matrix requires an admitted matrix request")
            spec.matrix.validate(self.matrix)
            from number_compiler.api.matrix_contracts import SourceTransferRequest

            trace = ObservationId.TEMPORAL_MATRIX_TRACE in self.observations.info
            if isinstance(self.matrix, SourceTransferRequest):
                if self.matrix.trace is not trace:
                    raise ValueError(
                        "matrix trace demand differs from its admitted request"
                    )
            elif trace:
                raise ValueError("matrix.trace requires source-transfer kind")
            if (
                spec.matrix.max_source_index is not None
                and self.index > spec.matrix.max_source_index
            ):
                raise ValueError("matrix source index exceeds admitted budget")
        elif self.matrix is not None:
            raise ValueError("matrix request requires --info temporal.matrix")

    @property
    def family(self) -> FamilyId:
        return self.execution.family

    @property
    def selector(self) -> SelectorId:
        return self.execution.selector

    @property
    def index(self) -> int:
        return self.execution.index

    @property
    def index_unit(self) -> IndexUnit:
        from number_compiler.api.family_registry import family_spec

        unit = family_spec(self.family).unit_for(self.selector)
        if unit is None:
            raise RuntimeError("registered selector has no declared index unit")
        return unit

    @property
    def presentation_index(self) -> IndexValue:
        return self.presentation.index.value(self.index)

    @property
    def requires_bounded_observer(self) -> bool:
        from number_compiler.api.family_registry import family_spec

        return family_spec(self.family).requires_bounded_observer(
            self.selector, self.observations.info
        )


def _matches_power10(index: int, exponent: int | None, max_bits: int) -> bool:
    if type(exponent) is not int or exponent < 0 or 3 * exponent >= max_bits:
        return False
    value = 1
    factor = 10
    remaining = exponent
    while remaining:
        if remaining & 1:
            value *= factor
            if value.bit_length() > max_bits:
                return False
        remaining >>= 1
        if remaining:
            factor *= factor
            if factor.bit_length() > max_bits:
                return False
    return value == index


__all__ = [
    "AntihydraObservationOptions",
    "CollatzEventObservationOptions",
    "CollatzTermObservationOptions",
    "CommaObservationOptions",
    "DoubleReverseObservationOptions",
    "FiveReverseObservationOptions",
    "XorRev8ObservationOptions",
    "IndexPresentation",
    "NoObservations",
    "ObservationOptions",
    "OutputFormat",
    "PresentationOptions",
    "PrimeObservationOptions",
    "QueryRequest",
    "ReverseAddObservationOptions",
    "SpecialObservationOptions",
]
