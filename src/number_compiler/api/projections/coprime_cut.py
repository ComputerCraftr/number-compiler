"""Explicit refusal for scalar requests outside the finite-cut CLI."""

from typing import TYPE_CHECKING, NoReturn

if TYPE_CHECKING:
    from number_compiler.api.number_api import NumberCompiler
    from number_compiler.api.query_types import CoprimeReverseCutQuery


def project(compiler: "NumberCompiler", query: "CoprimeReverseCutQuery") -> NoReturn:
    """Finite-cut observations use the source-bound CF owner instead."""
    raise ValueError("coprime-reverse-cut only supports explicit physical CF cuts")
