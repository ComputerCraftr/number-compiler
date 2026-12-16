"""Collatz observation options and shared validation for CLI requests."""

from dataclasses import dataclass

from number_compiler.api.observation_option_validation import (
    validate_info_names,
    validate_normalized_residue,
)
from number_compiler.api.observation_types import ObservationId
from number_compiler.arithmetic.contracts.input_validation import (
    is_exact_integer_tuple,
    require_integer,
)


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
        validate_info_names(self.info)
        if ObservationId.ARITHMETIC_NORMALIZED_RESIDUE in self.info:
            validate_normalized_residue(self.normalized_steps, self.normalized_bits)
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
        validate_info_names(self.info)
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

