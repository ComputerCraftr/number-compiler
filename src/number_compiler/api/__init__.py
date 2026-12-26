"""Stable public API facade for projected number terms."""

from typing import TYPE_CHECKING

from number_compiler.api.lazy_exports import resolve_export as _resolve_export

if TYPE_CHECKING:
    from number_compiler.api.number_api import (
        DoubleReverseTermPayload,
        FermatTermPayload,
        FiveReverseTermPayload,
        FormulaTermPayload,
        MersenneTermPayload,
        NumberCompiler,
        PoweredProjectionMetrics,
        PoweredReverseAddTermPayload,
        PrimeProjectionMetrics,
        ProjectedNumberTerm,
        ProjectionMetrics,
        ScalarTermPayload,
    )
    from number_compiler.api.observation_types import (
        IndexEncoding,
        IndexUnit,
        ObservationCategory,
        ObservationId,
        ObservationSpec,
        OutputFormat,
        OutputStatus,
        SelectorId,
    )
    from number_compiler.api.query_types import (
        AntihydraTermQuery,
        AntihydraVerifyQuery,
        CollatzEventQuery,
        CollatzTermQuery,
        CommaTermQuery,
        DoubleReverseTermQuery,
        ExecutionQuery,
        FermatTermQuery,
        FirstPalindromeQuery,
        FiveReverseTermQuery,
        MersenneTermQuery,
        PrimeTermQuery,
        ReverseAddTermQuery,
        Rule60TermQuery,
        Rule90TermQuery,
        TermQuery,
    )
    from number_compiler.api.xor_real import XorRealHighSupport, XorRealValue
    from number_compiler.arithmetic.contracts.family_identity import FamilyId
    from number_compiler.arithmetic.fields.certified_pi import PiOffset

__all__ = [
    "AntihydraTermQuery",
    "AntihydraVerifyQuery",
    "CollatzEventQuery",
    "CollatzTermQuery",
    "CommaTermQuery",
    "DoubleReverseTermPayload",
    "FiveReverseTermPayload",
    "DoubleReverseTermQuery",
    "FirstPalindromeQuery",
    "FiveReverseTermQuery",
    "ExecutionQuery",
    "FamilyId",
    "FermatTermPayload",
    "FermatTermQuery",
    "Rule60TermQuery",
    "Rule90TermQuery",
    "FormulaTermPayload",
    "IndexEncoding",
    "IndexUnit",
    "MersenneTermPayload",
    "MersenneTermQuery",
    "NumberCompiler",
    "ObservationCategory",
    "ObservationId",
    "ObservationSpec",
    "OutputFormat",
    "OutputStatus",
    "PiOffset",
    "XorRealValue",
    "XorRealHighSupport",
    "PoweredReverseAddTermPayload",
    "PrimeTermQuery",
    "ProjectedNumberTerm",
    "ProjectionMetrics",
    "PoweredProjectionMetrics",
    "PrimeProjectionMetrics",
    "ReverseAddTermQuery",
    "ScalarTermPayload",
    "SelectorId",
    "TermQuery",
]

_EXPORT_MODULES = {
    "AntihydraTermQuery": "number_compiler.api.query_types",
    "AntihydraVerifyQuery": "number_compiler.api.query_types",
    "CollatzEventQuery": "number_compiler.api.query_types",
    "CollatzTermQuery": "number_compiler.api.query_types",
    "CommaTermQuery": "number_compiler.api.query_types",
    "DoubleReverseTermQuery": "number_compiler.api.query_types",
    "FirstPalindromeQuery": "number_compiler.api.query_types",
    "FiveReverseTermQuery": "number_compiler.api.query_types",
    "DoubleReverseTermPayload": "number_compiler.api.number_api",
    "FiveReverseTermPayload": "number_compiler.api.number_api",
    "ExecutionQuery": "number_compiler.api.query_types",
    "FamilyId": "number_compiler.arithmetic.contracts.family_identity",
    "FermatTermPayload": "number_compiler.api.number_api",
    "FermatTermQuery": "number_compiler.api.query_types",
    "Rule60TermQuery": "number_compiler.api.query_types",
    "Rule90TermQuery": "number_compiler.api.query_types",
    "IndexEncoding": "number_compiler.api.observation_types",
    "IndexUnit": "number_compiler.api.observation_types",
    "FormulaTermPayload": "number_compiler.api.number_api",
    "MersenneTermPayload": "number_compiler.api.number_api",
    "MersenneTermQuery": "number_compiler.api.query_types",
    "NumberCompiler": "number_compiler.api.number_api",
    "PrimeTermQuery": "number_compiler.api.query_types",
    "PoweredReverseAddTermPayload": "number_compiler.api.number_api",
    "ProjectedNumberTerm": "number_compiler.api.number_api",
    "ProjectionMetrics": "number_compiler.api.number_api",
    "PoweredProjectionMetrics": "number_compiler.api.number_api",
    "PrimeProjectionMetrics": "number_compiler.api.number_api",
    "ObservationCategory": "number_compiler.api.observation_types",
    "ObservationId": "number_compiler.api.observation_types",
    "ObservationSpec": "number_compiler.api.observation_types",
    "OutputFormat": "number_compiler.api.observation_types",
    "OutputStatus": "number_compiler.api.observation_types",
    "PiOffset": "number_compiler.arithmetic.fields.certified_pi",
    "XorRealValue": "number_compiler.api.xor_real",
    "XorRealHighSupport": "number_compiler.api.xor_real",
    "ReverseAddTermQuery": "number_compiler.api.query_types",
    "ScalarTermPayload": "number_compiler.api.number_api",
    "SelectorId": "number_compiler.api.observation_types",
    "TermQuery": "number_compiler.api.query_types",
}


def __getattr__(name: str) -> object:
    return _resolve_export(name, _EXPORT_MODULES, globals())


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))
