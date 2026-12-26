"""Fail-closed proposal checker for the typed relative-cell Clang AST.

This checker does not authenticate the compiler, source, preprocessing, or
establish a C++-to-HOL theorem. Those are separate prerequisites.
"""

from typing import Any, cast


def _children(node: dict[str, Any]) -> list[dict[str, Any]]:
    value: object = node.get("inner", [])
    if not isinstance(value, list):
        raise ValueError("malformed AST children")
    result: list[dict[str, Any]] = []
    for item in cast(list[object], value):
        if not isinstance(item, dict):
            raise ValueError("malformed AST child")
        child = cast(dict[object, Any], item)
        if not all(isinstance(key, str) for key in child):
            raise ValueError("malformed AST key")
        result.append(cast(dict[str, Any], child))
    return result


def _no_macro(node: object) -> None:
    if isinstance(node, dict):
        if "expansionLoc" in node or "spellingLoc" in node:
            raise ValueError("macro expansion is outside the supported subset")
        for value in cast(dict[object, object], node).values():
            _no_macro(value)
    elif isinstance(node, list):
        for value in cast(list[object], node):
            _no_macro(value)


def _expression(node: dict[str, Any], names: dict[str, str]) -> object:
    kind = node.get("kind")
    children = _children(node)
    if node.get("type", {}).get("qualType") not in ("int", "const int"):
        raise ValueError("unsupported expression type")
    if kind in ("ParenExpr", "ImplicitCastExpr"):
        if len(children) != 1 or (
            kind == "ImplicitCastExpr" and node.get("castKind") != "LValueToRValue"
        ):
            raise ValueError("unsupported cast")
        return _expression(children[0], names)
    if kind == "DeclRefExpr" and not children:
        reference = node.get("referencedDecl", {})
        identifier = reference.get("id")
        if identifier not in names or reference.get("name") != names[identifier]:
            raise ValueError("unknown declaration")
        return names[identifier]
    if kind == "BinaryOperator" and node.get("opcode") in ("+", "*", "/", "%"):
        if len(children) != 2:
            raise ValueError("invalid binary expression")
        return (node["opcode"], *(_expression(child, names) for child in children))
    raise ValueError("unsupported expression")


def check_relative_cell(tree: dict[str, Any]) -> None:
    """Check one exact typed expression tree; accept no alternative semantics."""
    _no_macro(tree)
    if (
        tree.get("kind") != "FunctionDecl"
        or tree.get("name") != "relative_cell"
        or tree.get("type", {}).get("qualType") != "int (int, int, int, int, int)"
        or tree.get("constexpr") is not True
    ):
        raise ValueError("unexpected function declaration")
    children = _children(tree)
    parameters = ("multiplier", "base", "left", "digit", "right")
    if len(children) != 6:
        raise ValueError("unexpected function arity")
    names: dict[str, str] = {}
    for node, name in zip(children[:5], parameters, strict=True):
        if (
            node.get("kind") != "ParmVarDecl"
            or node.get("name") != name
            or node.get("type", {}).get("qualType") != "int"
            or not isinstance(node.get("id"), str)
            or node["id"] in names
        ):
            raise ValueError("unexpected parameter")
        names[node["id"]] = name
    body = children[5]
    statements = _children(body)
    if body.get("kind") != "CompoundStmt" or len(statements) != 3:
        raise ValueError("unexpected body")
    expected = (
        ("+", ("*", "multiplier", ("%", "digit", "base")), ("/", "left", "base")),
        ("+", ("*", "multiplier", ("%", "right", "base")), ("/", "digit", "base")),
    )
    for statement, name, expression in zip(
        statements[:2],
        ("left_intermediate", "right_intermediate"),
        expected,
        strict=True,
    ):
        declarations = _children(statement)
        if statement.get("kind") != "DeclStmt" or len(declarations) != 1:
            raise ValueError("unsupported declaration")
        declaration = declarations[0]
        values = _children(declaration)
        if (
            declaration.get("kind") != "VarDecl"
            or declaration.get("name") != name
            or declaration.get("type", {}).get("qualType") != "const int"
            or not isinstance(declaration.get("id"), str)
            or declaration["id"] in names
            or len(values) != 1
            or _expression(values[0], names) != expression
        ):
            raise ValueError("unexpected intermediate")
        names[declaration["id"]] = name
    result = statements[2]
    values = _children(result)
    if (
        result.get("kind") != "ReturnStmt"
        or len(values) != 1
        or _expression(values[0], names)
        != (
            "+",
            ("*", "multiplier", ("%", "left_intermediate", "base")),
            ("/", "right_intermediate", "base"),
        )
    ):
        raise ValueError("unexpected return")
