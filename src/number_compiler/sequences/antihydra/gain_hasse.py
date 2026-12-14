"""Source-issued, single gain-variable Hasse coefficient."""

from __future__ import annotations

from dataclasses import dataclass
from os import environ
from typing import TYPE_CHECKING

from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.fields.gain_coefficient import (
    GainWork,
    contract_gain_coefficient,
    gain_covector,
    gain_prefix_extent,
    gain_support_is_zero,
    uses_short_gain_binomial,
)
from number_compiler.arithmetic.fields.weighted_carry_adjoint import (
    adjoint_work,
    contract_carry_adjoint,
)
from number_compiler.hashlife.execution.dyadic_return_runs import RunArithmeticWorkspace

if TYPE_CHECKING:
    from number_compiler.sequences.antihydra.runtime import AntihydraArithmeticTerm


@dataclass(frozen=True, slots=True)
class GainCoefficient:
    """One modular coefficient and work performed for its bounded source."""

    value: int
    prefix_steps: int
    coefficient_terms: int
    algorithm: str
    factorial_steps: int
    block_reads: int
    work_units: int


def issue_gain_coefficient(
    term: AntihydraArithmeticTerm,
    horizon: int,
    order: int,
    precision: int,
    *,
    shifted: bool = False,
    max_work: int = 1_000_000,
) -> GainCoefficient:
    """Contract the exact parity prefix issued by the arithmetic image owner."""
    from number_compiler.sequences.antihydra.runtime import AntihydraArithmeticTerm

    extent = gain_prefix_extent(horizon, order, precision)
    if type(term) is not AntihydraArithmeticTerm:
        raise TypeError("gain demand requires an Antihydra arithmetic source")
    if type(shifted) is not bool:
        raise TypeError("gain coordinate must be Boolean")
    if term.requested != extent:
        raise ValueError("gain source has another prefix extent")
    work = GainWork(max_work)
    if order > horizon:
        term.engine.count("antihydra_gain_hasse_demands")
        term.engine.count("antihydra_gain_hasse_zero_calls")
        return GainCoefficient(0, 0, 0, "zero", 0, 0, 0)
    work.charge(extent + 1)
    if gain_support_is_zero(horizon, order, precision, work=work):
        # A zero receiving covector is independent of the carry path, but
        # an already-issued source must not bypass its binding checks.
        if term.arithmetic_workspace is not None:
            workspace = term.arithmetic_image()
            workspace.validate_payload(workspace.root_payload)
        term.engine.count("antihydra_gain_hasse_demands")
        term.engine.count("antihydra_gain_hasse_lucas_zero_calls")
        term.engine.count("antihydra_gain_hasse_work_units", work.used)
        return GainCoefficient(0, extent, 0, "lucas-zero", 0, 0, work.used)
    scratch_bits = 8 * (
        horizon.bit_length() + order.bit_length() + precision * precision
    )
    if not uses_short_gain_binomial(horizon, order, precision):
        coefficients = sum(
            (precision - 1) // size + 1 for size in range(1, precision + 1)
        )
        scratch_bits += coefficients * (precision + 256) + 128 * (2 * precision + 256)
    use_adjoint = (
        extent >= 8
        and max_work >= 100_000
        and environ.get("NUMBER_COMPILER_ENABLE_ANTIHYDRA_GAIN_ADJOINT") == "1"
    )
    scratch_owner = RunArithmeticWorkspace.for_ledger(
        term.ledger, "antihydra_gain_hasse"
    )
    with scratch_owner.scope() as scratch:
        scratch.require_bits(scratch_bits)
        if use_adjoint:
            workspace = term.arithmetic_image()
            workspace.validate_payload(workspace.root_payload)
            transfer = workspace.summary().transfer
            if transfer.upper != 3**extent or transfer.lower != 1 << extent:
                raise ValueError("gain source has another homogeneous transfer")
            weights, factorial_steps, block_reads, algorithm = gain_covector(
                horizon, order, precision, work=work
            )
            use_adjoint = work.used + adjoint_work(extent) <= work.limit
            if use_adjoint:
                try:
                    scratch.require_bits(scratch_bits + 8 * 512 * 64)
                except BlockContextBudgetExceeded:
                    use_adjoint = False
            if use_adjoint:
                initial, innovation = (0, 8) if shifted else (8, 0)
                value = initial * weights[0]
                if innovation:
                    value += innovation * sum(v << i for i, v in enumerate(weights[1:]))
                value -= contract_carry_adjoint(
                    -transfer.offset, weights[1:], precision, work=work
                )
                value %= 1 << precision
                workspace.validate_payload(workspace.root_payload)
            else:
                prefix = [0 if shifted else 8]
                _append_source_prefix(term, extent, 8 if shifted else 0, prefix)
                value = sum(a * b for a, b in zip(prefix, weights, strict=True))
                value %= 1 << precision
            prefix_length = extent + 1
        else:
            prefix = [0 if shifted else 8]
            if extent:
                _append_source_prefix(term, extent, 8 if shifted else 0, prefix)
            value, factorial_steps, block_reads, algorithm = contract_gain_coefficient(
                tuple(prefix), horizon, order, precision, work=work
            )
            prefix_length = len(prefix)

    result = GainCoefficient(
        value, extent, prefix_length, algorithm, factorial_steps, block_reads, work.used
    )
    term.engine.count("antihydra_gain_hasse_work_units", work.used)
    term.engine.count("antihydra_gain_hasse_demands")
    term.engine.count("antihydra_gain_hasse_source_bits", extent)
    term.engine.count("antihydra_gain_hasse_coefficient_terms", prefix_length)
    term.engine.count("antihydra_gain_hasse_factorial_steps", factorial_steps)
    term.engine.count("antihydra_gain_hasse_block_reads", block_reads)
    term.engine.count("antihydra_gain_hasse_" + algorithm.replace("-", "_") + "_calls")
    return result


def _append_source_prefix(
    term: AntihydraArithmeticTerm, extent: int, innovation: int, prefix: list[int]
) -> None:
    workspace = term.arithmetic_image()
    if workspace.steps != extent:
        raise ValueError("gain source has another authenticated extent")
    position = 0
    for start, width, word in workspace.branch_segments():
        if start != position or width < 1 or position + width > extent:
            raise ValueError("gain source prefix has invalid ordered support")
        for bit in range(width):
            parity = (word >> bit) & 1
            prefix.append((innovation - parity) << position)
            position += 1
    if position != extent:
        raise ValueError("gain source prefix is incomplete")
