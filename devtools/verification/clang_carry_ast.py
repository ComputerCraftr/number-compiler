"""Fail-closed proposal checker for the typed relative-cell Clang AST.

This checker does not authenticate the compiler, source, preprocessing, or
establish a C++-to-HOL theorem. Those are separate prerequisites.
"""

from typing import Any, cast


def ast_children(node: dict[str, Any]) -> list[dict[str, Any]]:
    value: object = node.get("inner", [])
    if not isinstance(value, list):
        raise ValueError("malformed AST children")
    if len(cast(list[object], value)) > 256:
        raise ValueError("AST child list exceeds budget")
    result: list[dict[str, Any]] = []
    for item in cast(list[object], value):
        if not isinstance(item, dict):
            raise ValueError("malformed AST child")
        child = cast(dict[object, Any], item)
        if not all(isinstance(key, str) for key in child):
            raise ValueError("malformed AST key")
        result.append(cast(dict[str, Any], child))
    return result


def check_no_macro(node: object) -> None:
    pending: list[object] = [node]
    visited = 0
    while pending:
        visited += 1
        if visited > 16384:
            raise ValueError("AST exceeds macro-scan budget")
        current = pending.pop()
        if isinstance(current, dict):
            if "expansionLoc" in current or "spellingLoc" in current:
                raise ValueError("macro expansion is outside the supported subset")
            if (
                len(cast(dict[object, object], current)) + len(pending) + visited
                > 16384
            ):
                raise ValueError("AST exceeds macro-scan budget")
            pending.extend(cast(dict[object, object], current).values())
        elif isinstance(current, list):
            if len(cast(list[object], current)) + len(pending) + visited > 16384:
                raise ValueError("AST exceeds macro-scan budget")
            pending.extend(cast(list[object], current))


def _expression(node: dict[str, Any], names: dict[str, str]) -> object:
    pending: list[tuple[dict[str, Any], bool]] = [(node, False)]
    values: list[object] = []
    visited = 0
    while pending:
        visited += 1
        if visited > 256:
            raise ValueError("AST exceeds expression budget")
        current, complete = pending.pop()
        kind = current.get("kind")
        if complete:
            if len(values) < 2:
                raise ValueError("incomplete binary expression")
            right = values.pop()
            left = values.pop()
            values.append((current["opcode"], left, right))
            continue
        children = ast_children(current)
        if current.get("type", {}).get("qualType") not in ("int", "const int"):
            raise ValueError("unsupported expression type")
        if kind in ("ParenExpr", "ImplicitCastExpr"):
            if len(children) != 1 or (
                kind == "ImplicitCastExpr"
                and current.get("castKind") != "LValueToRValue"
            ):
                raise ValueError("unsupported cast")
            pending.append((children[0], False))
        elif kind == "DeclRefExpr" and not children:
            reference = current.get("referencedDecl", {})
            identifier = reference.get("id")
            if identifier not in names or reference.get("name") != names[identifier]:
                raise ValueError("unknown declaration")
            values.append(names[identifier])
        elif kind == "BinaryOperator" and current.get("opcode") in ("+", "*", "/", "%"):
            if len(children) != 2:
                raise ValueError("invalid binary expression")
            pending.append((current, True))
            pending.append((children[1], False))
            pending.append((children[0], False))
        else:
            raise ValueError("unsupported expression")
    if len(values) != 1:
        raise ValueError("invalid expression result")
    return values[0]


def elaborate_relative_cell(tree: dict[str, Any]) -> str:
    """Lower the supported, checked AST into a typed HOL expression.

    The caller must separately authenticate the compiler capture.  The result
    uses named C++ division and remainder operators, whose signed semantics
    and overflow preconditions are obligations of the consuming theory.
    """
    check_no_macro(tree)
    if (
        tree.get("kind") != "FunctionDecl"
        or tree.get("name") != "relative_cell"
        or tree.get("type", {}).get("qualType") != "int (int, int, int, int, int)"
        or tree.get("constexpr") is not True
    ):
        raise ValueError("unexpected function declaration")
    children = ast_children(tree)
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
    statements = ast_children(body)
    if body.get("kind") != "CompoundStmt" or len(statements) != 3:
        raise ValueError("unexpected body")
    expected = (
        ("+", ("*", "multiplier", ("%", "digit", "base")), ("/", "left", "base")),
        ("+", ("*", "multiplier", ("%", "right", "base")), ("/", "digit", "base")),
    )
    bindings: list[tuple[str, object]] = []
    for statement, name, expression in zip(
        statements[:2],
        ("left_intermediate", "right_intermediate"),
        expected,
        strict=True,
    ):
        declarations = ast_children(statement)
        if statement.get("kind") != "DeclStmt" or len(declarations) != 1:
            raise ValueError("unsupported declaration")
        declaration = declarations[0]
        values = ast_children(declaration)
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
        bindings.append((name, _expression(values[0], names)))
        names[declaration["id"]] = name
    result = statements[2]
    values = ast_children(result)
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
    result_expression = _expression(values[0], names)

    def render(expression: object) -> str:
        pending = [(expression, False)]
        rendered: list[str] = []
        while pending:
            item, complete = pending.pop()
            if isinstance(item, str):
                rendered.append(item)
            elif isinstance(item, tuple):
                node = cast(tuple[object, ...], item)
                if len(node) != 3:
                    raise ValueError("malformed elaborated operator")
                operator, left, right = node
                if operator not in ("+", "*", "/", "%"):
                    raise ValueError("unsupported elaborated operator")
                if complete:
                    right_text, left_text = rendered.pop(), rendered.pop()
                    if operator in ("+", "*"):
                        rendered.append(f"({left_text} {operator} {right_text})")
                    else:
                        name = "clang_cxx_div" if operator == "/" else "clang_cxx_rem"
                        rendered.append(f"({name} {left_text} {right_text})")
                else:
                    pending.extend(((node, True), (right, False), (left, False)))
            else:
                raise ValueError("invalid elaborated expression")
        if len(rendered) != 1:
            raise ValueError("invalid elaborated expression")
        return rendered[0]

    return (
        "(let "
        + "; ".join(f"{name} = {render(expression)}" for name, expression in bindings)
        + f" in {render(result_expression)})"
    )


def check_relative_cell(tree: dict[str, Any]) -> None:
    """Check one exact typed expression tree; accept no alternative semantics."""
    elaborate_relative_cell(tree)
