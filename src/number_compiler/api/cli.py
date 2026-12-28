"""Family-first CLI; parsing, execution owners and rendering have separate roles."""

from __future__ import annotations

import json
import sys

from number_compiler.api import cli_render as _rendering
from number_compiler.api.cli_oeis import OEISProjection, OEISRequest
from number_compiler.api.cli_requests import parse_request
from number_compiler.api.cli_types import QueryRequest
from number_compiler.api.comma_entry_cli import CommaEntryRequest, execute_comma_entry
from number_compiler.api.observation_types import IndexUnit, OutputFormat, SelectorId
from number_compiler.api.output_schema import (
    JsonValue,
    QueryResult,
    UnresolvedErrorPacket,
    query_result,
)
from number_compiler.api.query_types import (
    FirstPalindromeQuery,
    PrimeTermQuery,
    is_term_query,
)
from number_compiler.api.rational_double_reverse_cli import (
    MarkedReverseRequest,
    RationalDoubleReverseRequest,
    SquareRootDoubleReverseRequest,
    execute_marked_reverse,
    execute_rational_double_reverse,
    execute_square_root_double_reverse,
)
from number_compiler.api.registry_adapters import resolve_scalar_value_adapter
from number_compiler.api.registry_cli import family_listing
from number_compiler.api.xor_issued_cut_cli import (
    XorFixedMarkerBandRequest,
    XorIssuedCutRequest,
    execute_xor_fixed_marker_band,
    execute_xor_issued_cut,
)
from number_compiler.api.y1_cf_observation import (
    RationalCutCFRequest,
    Y1CFRequest,
    execute_rational_cut_cf,
    execute_y1_cf,
)
from number_compiler.arithmetic.contracts.block_effect import BlockContextBudgetExceeded
from number_compiler.arithmetic.contracts.input_validation import require_integer
from number_compiler.arithmetic.contracts.unresolved_term import UnresolvedSequenceTerm
from number_compiler.resources.budget_exhausted import BudgetExhausted


def _unresolved_packet(
    request: QueryRequest | OEISRequest, error: UnresolvedSequenceTerm
) -> UnresolvedErrorPacket:
    return {
        "code": "unresolved_sequence_boundary",
        "requested_index": request.presentation_index,
        "certified_max_index": error.certified_max_index,
        "certificate_id": error.certificate_id,
        "reason": error.reason,
    }


def _response_packet(
    request: QueryRequest | OEISRequest,
    value: str | None,
    info: dict[str, dict[str, JsonValue]],
    boundary: UnresolvedSequenceTerm | None,
) -> QueryResult:
    if isinstance(request, OEISRequest):
        name = request.public_name or request.command.identifier
        unit = request.command.index_unit
    else:
        name, unit = request.public_name or request.family.value, request.index_unit
    return query_result(
        family=name,
        index=request.presentation_index,
        index_unit=unit.value,
        output_base=request.presentation.output_base,
        value=value,
        info=info,
        error=None if boundary is None else _unresolved_packet(request, boundary),
    )


def _execute(
    request: QueryRequest, shared_cache: bool
) -> tuple[
    str | None, dict[str, dict[str, JsonValue]], UnresolvedSequenceTerm | None, bool
]:
    """Consume a registered scalar path or prepare the demanded query context."""
    execution = request.execution
    if isinstance(execution, FirstPalindromeQuery):
        from number_compiler.api.number_api import NumberCompiler

        compiler = NumberCompiler(max_cached_terms=0, shared_cache=shared_cache)
        hit = compiler.first_palindrome(execution)
        event: dict[str, JsonValue] = {
            "first_generation": hit,
            "searched_through": execution.horizon if hit is None else hit,
        }
        return (
            (None if request.presentation.format is OutputFormat.JSON else "none")
            if hit is None
            else _rendering.radix_string(hit, 10),
            {SelectorId.FIRST_PALINDROME.value: event}
            if request.presentation.format is OutputFormat.JSON
            else {},
            None,
            False,
        )
    if (
        is_term_query(execution)
        and not request.observations.info
        and not request.presentation.no_value
        and request.presentation.output_base == 10
        and request.presentation.index.exponent is None
        and request.presentation.format in (OutputFormat.VALUE, OutputFormat.JSON)
    ):
        adapter = resolve_scalar_value_adapter(execution)
        if adapter is not None:
            scalar = require_integer(
                adapter(execution, shared_cache), "output value", 0
            )
            bits = max(1, scalar.bit_length())
            if bits > request.presentation.max_output_bits:
                raise BudgetExhausted(
                    f"output exceeds --max-output-bits ({request.presentation.max_output_bits})"
                )
            return _rendering.radix_string(scalar, 10), {}, None, False
    from number_compiler.api.cli_context import QueryContext, information_unresolved
    from number_compiler.api.number_api import NumberCompiler

    compiler = (
        NumberCompiler(
            max_context_nodes=10000,
            max_cache_entries=20000,
            shared_cache=shared_cache,
        )
        if request.requires_bounded_observer
        else (
            NumberCompiler()
            if shared_cache is True
            else NumberCompiler(shared_cache=shared_cache)
        )
    )
    with QueryContext(request, compiler) as context:
        context.admit_observation_extents()
        value = None
        if request.selector is SelectorId.NTH and not request.presentation.no_value:
            value = (
                (
                    context.term.symbolic
                    if request.presentation.index.exponent is None
                    else context.term.symbolic_expression.render(
                        f"10^{request.presentation.index.exponent}"
                    )
                )
                if request.presentation.format is OutputFormat.SYMBOLIC
                else _rendering.render_value(
                    context.term,
                    output_base=request.presentation.output_base,
                    max_bits=request.presentation.max_output_bits,
                )
            )
        info = context.information()
        return value, info, context.unresolved_boundary, information_unresolved(info)


def _prime_count(
    index: int, shared_cache: bool, counters: dict[str, int] | None = None
) -> int:
    from number_compiler.sequences.prime.select import PrimePrefixRank

    budgets = PrimeTermQuery(0)
    owner = PrimePrefixRank(
        max_states=budgets.max_prime_states,
        max_work=budgets.max_prime_work,
        max_stages=budgets.max_prime_stages,
        shared_cache=shared_cache,
    )
    try:
        value = owner.count_leq(index)
        if counters is not None:
            counters.update(owner.dag.ledger.counters)
        return value
    finally:
        owner.close()


def _execute_oeis(
    request: OEISRequest, shared_cache: bool
) -> tuple[
    str | None, dict[str, dict[str, JsonValue]], UnresolvedSequenceTerm | None, bool
]:
    command, native = request.command, request.native
    if command.projection is OEISProjection.COMMA_BRANCH:
        return _execute_comma_branch(request, shared_cache)
    if native is not None and command.divisor == 1:
        rendered_value, native_info, boundary, unresolved = _execute(
            native, shared_cache
        )
        if "metrics" in native_info:
            native_info["metrics"].update(
                {
                    "family": command.identifier,
                    "index": request.presentation_index,
                    "index_unit": IndexUnit.OEIS_INDEX.value,
                }
            )
        return rendered_value, native_info, boundary, unresolved
    ceiling = request.presentation.max_output_bits
    info: dict[str, dict[str, JsonValue]] = {}
    ledger = None
    direct_counters: dict[str, int] | None = None
    if request.metrics_requested:
        from number_compiler.resources.ledger import ResourceLedger

        if command.projection is OEISProjection.COLLATZ_FIRST_ONE:
            ledger = ResourceLedger(10_000, 20_000)
        elif command.projection is OEISProjection.POW5_DIGITS:
            ledger = ResourceLedger()
        elif command.projection is OEISProjection.PRIME_COUNT:
            direct_counters = {}
    if command.projection is OEISProjection.POW5_DIGITS:
        from number_compiler.sequences.antihydra.mahler_pow5_digit_receiver import (
            pow5_row_digits,
        )

        digits = pow5_row_digits(
            request.index, max_bits=ceiling, shared_cache=shared_cache, ledger=ledger
        )
        if request.presentation.output_base == 10:
            info = _oeis_direct_metrics(request, ledger.counters if ledger else None)
            return digits.decode("ascii"), info, None, False
        from number_compiler.arithmetic.fields.radix import value_from_lsd_digits

        value = value_from_lsd_digits((digit - 48 for digit in reversed(digits)), 10)
    elif command.projection is OEISProjection.COLLATZ_FIRST_ONE:
        from number_compiler.sequences.collatz.execution.first_hit import (
            first_collatz_one,
        )

        value = first_collatz_one(
            request.index, max_steps=4096, max_state_bits=4096, ledger=ledger
        )
    elif command.projection is OEISProjection.PRIME_COUNT:
        value = _prime_count(request.index, shared_cache, direct_counters)
    elif request.index == 0 and command.value_at_zero is not None:
        value = command.value_at_zero
    else:
        if native is None or not is_term_query(native.execution):
            raise AssertionError("OEIS term route requires an admitted native query")
        from number_compiler.api.number_api import NumberCompiler

        compiler = NumberCompiler(shared_cache=shared_cache)
        cap = native.presentation.max_output_bits
        if request.metrics_requested:
            from number_compiler.api.cli_context import QueryContext

            with QueryContext(native, compiler) as context:
                endpoint = context.term.materialize(max_bits=cap)
                info = context.information()
            metrics = info["metrics"]
            metrics.update(
                {
                    "family": command.identifier,
                    "index": request.presentation_index,
                    "index_unit": IndexUnit.OEIS_INDEX.value,
                    "projection_scope": "native_term_before_exact_division",
                }
            )
        else:
            endpoint = compiler.nth(native.execution, max_bits=cap)
        value, remainder = divmod(endpoint, command.divisor)
        if remainder:
            raise ValueError(
                "native term is not divisible by the OEIS route multiplier"
            )
    if value.bit_length() > ceiling:
        raise BudgetExhausted(f"output exceeds --max-output-bits ({ceiling})")
    if native is None:
        info = _oeis_direct_metrics(
            request, ledger.counters if ledger is not None else direct_counters
        )
    return (
        _rendering.radix_string(value, request.presentation.output_base),
        info,
        None,
        False,
    )


def _execute_comma_branch(
    request: OEISRequest, shared_cache: bool
) -> tuple[
    str | None, dict[str, dict[str, JsonValue]], UnresolvedSequenceTerm | None, bool
]:
    """Read one source-bound fork without constructing a term endpoint."""
    from number_compiler.api.json_output import json_integers
    from number_compiler.resources.temporal_diagnostic_records import (
        METRICS_SCHEMA_VERSION,
    )
    from number_compiler.resources.temporal_diagnostics import (
        collect_temporal_diagnostics_snapshot,
        temporal_diagnostics_json,
    )
    from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm

    name = request.public_name or request.command.identifier
    info: dict[str, dict[str, JsonValue]] = {}
    certificate_unresolved = False
    owner = None
    try:
        if not request.presentation.no_value or request.certificate_requested:
            owner = RankFreeCommaTerm(
                1,
                max_states=request.max_comma_states,
                max_work=request.max_comma_work,
                shared_cache=shared_cache,
            )
        if request.presentation.no_value:
            value = None
        else:
            if owner is None:
                raise AssertionError("branch owner unavailable")
            bit = owner.branch(request.index)
            value = _rendering.radix_string(bit, request.presentation.output_base)
        if request.certificate_requested:
            if owner is None:
                raise AssertionError("branch certificate owner unavailable")
            packet = owner.certificate_status()
            packet.update(
                kind="safety.certificate",
                index=request.presentation_index,
                index_unit=request.command.index_unit.value,
            )
            info["safety.certificate"] = json_integers(packet)
            certificate_unresolved = packet.get("status") != "available"
        if request.metrics_requested:
            metrics: dict[str, JsonValue] = {
                "schema_version": METRICS_SCHEMA_VERSION,
                "family": name,
                "kind": "metrics",
                "index": request.presentation_index,
                "index_unit": request.command.index_unit.value,
            }
            if owner is None or request.presentation.no_value:
                metrics["execution_metrics_scope"] = "not_requested"
            else:
                metrics["execution_metrics_scope"] = "current_query_ledger_snapshot"
                metrics["execution_metrics"] = json_integers(
                    temporal_diagnostics_json(
                        collect_temporal_diagnostics_snapshot(owner.ledger)
                    )
                )
            info["metrics"] = metrics
        return value, info, None, certificate_unresolved
    except PermissionError as error:
        raise ValueError(str(error)) from error
    finally:
        if owner is not None:
            owner.close()


def _oeis_direct_metrics(
    request: OEISRequest, counters: dict[str, int] | None
) -> dict[str, dict[str, JsonValue]]:
    if not request.metrics_requested:
        return {}
    from number_compiler.resources.temporal_diagnostic_records import (
        METRICS_SCHEMA_VERSION,
    )

    return {
        "metrics": {
            "schema_version": METRICS_SCHEMA_VERSION,
            "family": request.command.identifier,
            "kind": "metrics",
            "index": request.presentation_index,
            "index_unit": IndexUnit.OEIS_INDEX.value,
            "status": "available" if counters is not None else "unavailable",
            "execution_metrics_scope": (
                "unavailable_for_this_boundary"
                if counters is None
                else "current_query_ledger_snapshot"
            ),
            **({"source_work": dict(counters)} if counters is not None else {}),
        }
    }


def _main(argv: list[str] | None = None, *, shared_cache: bool = True) -> int:
    """Execute the CLI; embedded validation may disable process-cache reuse."""
    if argv is not None and (
        type(argv) is not list or any(type(v) is not str for v in argv)
    ):
        print("number-compiler: argv must be a list of strings", file=sys.stderr)
        return 2
    request: (
        QueryRequest
        | OEISRequest
        | CommaEntryRequest
        | MarkedReverseRequest
        | RationalDoubleReverseRequest
        | SquareRootDoubleReverseRequest
        | Y1CFRequest
        | RationalCutCFRequest
        | XorIssuedCutRequest
        | XorFixedMarkerBandRequest
        | None
    ) = None
    try:
        request = parse_request(list(sys.argv[1:]) if argv is None else argv)
        if request is None:
            print("\n".join(family_listing()))
            return 0
        if isinstance(request, CommaEntryRequest):
            return execute_comma_entry(request, shared_cache=shared_cache)
        if isinstance(request, XorFixedMarkerBandRequest):
            return execute_xor_fixed_marker_band(request, shared_cache=shared_cache)
        if isinstance(request, XorIssuedCutRequest):
            return execute_xor_issued_cut(request, shared_cache=shared_cache)
        if isinstance(request, MarkedReverseRequest):
            return execute_marked_reverse(request)
        if isinstance(request, RationalDoubleReverseRequest):
            return execute_rational_double_reverse(request, shared_cache=shared_cache)
        if isinstance(request, Y1CFRequest):
            return execute_y1_cf(request)
        if isinstance(request, RationalCutCFRequest):
            return execute_rational_cut_cf(request)
        if isinstance(request, SquareRootDoubleReverseRequest):
            return execute_square_root_double_reverse(
                request, shared_cache=shared_cache
            )
        from number_compiler.api.json_output import json_integers

        if isinstance(request, OEISRequest):
            value, info, boundary, info_refusal = _execute_oeis(request, shared_cache)
        else:
            value, info, boundary, info_refusal = _execute(request, shared_cache)
            if request.public_name and "metrics" in info:
                info["metrics"]["family"] = request.public_name
        if request.presentation.format is OutputFormat.JSON:
            print(
                json.dumps(
                    json_integers(_response_packet(request, value, info, boundary)),
                    sort_keys=True,
                )
            )
        else:
            if value is not None:
                print(value)
            if info:
                print(json.dumps(json_integers(info), sort_keys=True), file=sys.stderr)
        if boundary is not None:
            if request.presentation.format is not OutputFormat.JSON:
                print(f"number-compiler: {boundary}", file=sys.stderr)
            return 3
        return 3 if info_refusal else 0
    except UnresolvedSequenceTerm as exc:
        # No endpoint or symbolic value is published across an unproved boundary.
        if (
            isinstance(request, (QueryRequest, OEISRequest))
            and request.presentation.format is OutputFormat.JSON
        ):
            from number_compiler.api.json_output import json_integers

            print(
                json.dumps(
                    json_integers(_response_packet(request, None, {}, exc)),
                    sort_keys=True,
                )
            )
        else:
            print(
                f"number-compiler: {exc}; certified through index "
                f"{exc.certified_max_index}",
                file=sys.stderr,
            )
        return 3
    except (BudgetExhausted, BlockContextBudgetExceeded) as exc:
        if (
            request is not None and request.presentation.format is OutputFormat.JSON
        ) or (request is None and getattr(exc, "output_format", None) == "json"):
            print(
                json.dumps(
                    {"status": "budget_exhausted", "error": {"message": str(exc)}},
                    sort_keys=True,
                )
            )
        else:
            print(f"number-compiler: {exc}", file=sys.stderr)
        return 2
    except (
        ValueError,
        TypeError,
        IndexError,
        OverflowError,
    ) as exc:
        print(f"number-compiler: {exc}", file=sys.stderr)
        return 2


def main(argv: list[str] | None = None, *, shared_cache: bool = True) -> int:
    """Execute one CLI query with a bounded root-check lifetime."""
    arguments = sys.argv[1:] if argv is None else argv
    if type(arguments) is list and any(
        type(arg) is str and ("root(" in arg or "sqrt(" in arg) for arg in arguments
    ):
        from number_compiler.sequences.double_reverse.radix_window import (
            root_check_scope,
        )

        with root_check_scope():
            return _main(argv, shared_cache=shared_cache)
    return _main(argv, shared_cache=shared_cache)


__all__ = ["main"]
