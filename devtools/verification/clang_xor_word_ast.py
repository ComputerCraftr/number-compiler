"""Fail-closed typed AST elaboration for the actual selected octal word row.

A parsed AST is not authenticated build evidence or a C++ refinement proof.
The caller must bind it to the production compiler, inputs, object and wheel.
"""

from typing import Any, cast

from devtools.verification.clang_carry_ast import ast_children, check_no_macro

_U64 = {"std::uint64_t", "const std::uint64_t"}
_U32 = {"unsigned int", "const unsigned int"}


def _type(node: dict[str, Any]) -> str:
    value = node.get("type")
    if not isinstance(value, dict):
        raise ValueError("missing typed XOR AST node")
    fields = cast(dict[str, object], value)
    qualtype = fields.get("qualType")
    if not isinstance(qualtype, str):
        raise ValueError("missing typed XOR AST node")
    return qualtype


def _expr(node: dict[str, Any], names: dict[str, str], *, depth: int = 0) -> object:
    if depth > 48:
        raise ValueError("XOR AST expression exceeds depth budget")
    kind = node.get("kind")
    children = ast_children(node)
    ty = _type(node)
    if kind in ("ParenExpr", "ImplicitCastExpr", "CXXStaticCastExpr"):
        if len(children) != 1:
            raise ValueError("invalid XOR AST cast")
        child_type = _type(children[0])
        if kind == "ParenExpr" and ty != child_type:
            raise ValueError("invalid XOR parenthesis type")
        if kind == "ImplicitCastExpr":
            cast = node.get("castKind")
            if cast == "LValueToRValue":
                if child_type.removeprefix("const ") != ty:
                    raise ValueError("invalid XOR load type")
            elif cast == "IntegralCast":
                if not (
                    (child_type in _U32 and ty in _U64)
                    or (child_type in _U64 and ty in _U32)
                    or (child_type == "int" and ty in _U32)
                ):
                    raise ValueError("unsupported XOR integer cast")
            else:
                raise ValueError("unsupported XOR implicit cast")
        if kind == "CXXStaticCastExpr" and (
            node.get("castKind") != "NoOp" or ty not in _U32
        ):
            raise ValueError("unsupported XOR explicit cast")
        return _expr(children[0], names, depth=depth + 1)
    if kind == "DeclRefExpr" and not children:
        ref = node.get("referencedDecl", {})
        ident = ref.get("id")
        if ident not in names or ref.get("name") != names[ident] or _type(ref) != ty:
            raise ValueError("unknown or mistyped XOR AST declaration")
        return names[ident]
    if kind == "IntegerLiteral" and not children and ty == "int":
        value = node.get("value")
        if value not in ("2", "3"):
            raise ValueError("unexpected XOR literal")
        return int(value)
    if kind == "MemberExpr" and len(children) == 1:
        name = node.get("name")
        if name not in ("mask", "bits") or ty not in _U64 | _U32:
            raise ValueError("unexpected XOR geometry field")
        if _expr(children[0], names, depth=depth + 1) != "bounds":
            raise ValueError("unbound XOR geometry field")
        if (name == "mask" and ty not in _U64) or (name == "bits" and ty not in _U32):
            raise ValueError("wrong XOR geometry type")
        return "bounds." + name
    if kind == "BinaryOperator" and len(children) == 2:
        opcode = node.get("opcode")
        if opcode not in ("+", "*", "^", "&", ">>", "/"):
            raise ValueError("unsupported XOR AST operator")
        operand_types = tuple(_type(child) for child in children)
        if opcode in ("*", "^", "&"):
            valid = ty in _U64 and all(item in _U64 for item in operand_types)
        elif opcode == ">>":
            valid = ty in _U64 and operand_types[0] in _U64 and operand_types[1] in _U32
        elif opcode == "+":
            valid = (ty in _U64 and all(item in _U64 for item in operand_types)) or (
                ty == "int" and operand_types == ("int", "int")
            )
        else:
            valid = ty == "int" and operand_types == ("int", "int")
        if not valid:
            raise ValueError("wrong XOR arithmetic type")
        return (opcode, *(_expr(c, names, depth=depth + 1) for c in children))
    if kind == "CallExpr" and len(children) == 2 and ty == "int":
        callee = children[0]
        nested = ast_children(callee)
        if (
            callee.get("kind") != "ImplicitCastExpr"
            or callee.get("castKind") != "FunctionToPointerDecay"
            or len(nested) != 1
            or nested[0].get("kind") != "DeclRefExpr"
            or nested[0].get("referencedDecl", {}).get("name") != "bit_width"
        ):
            raise ValueError("unsupported XOR extent call")
        return ("bit_width", _expr(children[1], names, depth=depth + 1))
    raise ValueError("unsupported XOR AST expression")


def elaborate_octal_one_row(tree: dict[str, Any]) -> tuple[str, str]:
    """Return source-derived HOL terms for the packed digits and outlet only."""
    check_no_macro(tree)
    if tree.get("kind") != "FunctionDecl" or tree.get("name") != "one_row":
        raise ValueError("expected the selected octal row")
    if (
        _type(tree)
        != "Row (std::uint64_t, std::uint64_t, unsigned int, unsigned int, Geometry)"
    ):
        raise ValueError("wrong selected octal row signature")
    nodes = ast_children(tree)
    expected = (
        ("source", _U64),
        ("reflected", _U64),
        ("mode", _U32),
        ("inlet", _U32),
        ("bounds", {"Geometry"}),
    )
    if len(nodes) != 6:
        raise ValueError("wrong selected octal row body")
    names: dict[str, str] = {}
    for node, (name, types) in zip(nodes[:5], expected, strict=True):
        ident = node.get("id")
        if (
            node.get("kind") != "ParmVarDecl"
            or node.get("name") != name
            or _type(node) not in types
            or not isinstance(ident, str)
            or ident in names
        ):
            raise ValueError("wrong selected octal parameter")
        names[ident] = name
    body = nodes[5]
    statements = ast_children(body)
    if body.get("kind") != "CompoundStmt" or len(statements) != 3:
        raise ValueError("unexpected selected octal control flow")
    expected_defs = (
        ("product", ("+", ("*", "mode", "reflected"), "inlet")),
        ("digits", ("&", ("^", "source", "product"), "bounds.mask")),
    )
    expressions: dict[str, object] = {}
    for statement, (name, expected_expr) in zip(
        statements[:2], expected_defs, strict=True
    ):
        declarations = ast_children(statement)
        if statement.get("kind") != "DeclStmt" or len(declarations) != 1:
            raise ValueError("unexpected selected octal declaration")
        declaration = declarations[0]
        ident = declaration.get("id")
        children = ast_children(declaration)
        if (
            declaration.get("kind") != "VarDecl"
            or declaration.get("name") != name
            or _type(declaration) != "const std::uint64_t"
            or not isinstance(ident, str)
            or ident in names
            or len(children) != 1
            or _expr(children[0], names) != expected_expr
        ):
            raise ValueError("unexpected selected octal arithmetic")
        expressions[name] = _expr(children[0], names)
        names[ident] = name
    result = statements[2]
    result_nodes = ast_children(result)
    if result.get("kind") != "ReturnStmt" or len(result_nodes) != 1:
        raise ValueError("unexpected selected octal return")
    row = result_nodes[0]
    fields = ast_children(row)
    if row.get("kind") != "InitListExpr" or _type(row) != "Row" or len(fields) != 3:
        raise ValueError("unexpected selected octal row")
    actual = tuple(_expr(field, names) for field in fields)
    if actual != (
        "digits",
        (">>", "product", "bounds.bits"),
        ("/", ("+", ("bit_width", "digits"), 2), 3),
    ):
        raise ValueError("unexpected selected octal response")

    def render(value: object) -> str:
        if isinstance(value, str):
            if value in expressions:
                return render(expressions[value])
            return {"bounds.mask": "mask", "bounds.bits": "bits"}.get(value, value)
        if not isinstance(value, tuple):
            raise ValueError("unsupported XOR expression projection")
        parts = cast(tuple[object, ...], value)
        if len(parts) != 3:
            raise ValueError("unsupported XOR expression projection")
        op, lhs, rhs = parts
        left, right = render(lhs), render(rhs)
        if op in ("+", "*"):
            return f"(({left} {op} {right}) mod 2^64)"
        if op in ("^", "&"):
            symbol = "XOR" if op == "^" else "AND"
            return f"({left} {symbol} {right})"
        if op == ">>":
            return f"({left} div 2^{right})"
        raise ValueError("unsupported XOR expression projection")

    return render(expressions["digits"]), f"({render(actual[1])} mod 2^32)"
