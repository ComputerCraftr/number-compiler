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


def _expr(node: dict[str, Any], names: dict[str, str]) -> object:
    pending: list[tuple[dict[str, Any], bool, int]] = [(node, False, 0)]
    values: list[object] = []
    visited = 0
    while pending:
        current, complete, depth = pending.pop()
        visited += 1
        if visited > 256 or depth > 48:
            raise ValueError("XOR AST expression exceeds traversal budget")
        kind = current.get("kind")
        children = ast_children(current)
        ty = _type(current)
        if complete:
            if kind == "BinaryOperator":
                if len(values) < 2:
                    raise ValueError("incomplete XOR binary expression")
                right = values.pop()
                left = values.pop()
                values.append((current["opcode"], left, right))
            elif kind == "MemberExpr":
                if not values or values.pop() != "bounds":
                    raise ValueError("unbound XOR geometry field")
                values.append("bounds." + current["name"])
            elif kind == "CallExpr":
                if not values:
                    raise ValueError("incomplete XOR extent call")
                values.append(("bit_width", values.pop()))
            else:
                raise ValueError("invalid XOR expression continuation")
            continue
        if kind in ("ParenExpr", "ImplicitCastExpr", "CXXStaticCastExpr"):
            if len(children) != 1:
                raise ValueError("invalid XOR AST cast")
            child_type = _type(children[0])
            if kind == "ParenExpr" and ty != child_type:
                raise ValueError("invalid XOR parenthesis type")
            if kind == "ImplicitCastExpr":
                cast_kind = current.get("castKind")
                if cast_kind == "LValueToRValue":
                    if child_type.removeprefix("const ") != ty:
                        raise ValueError("invalid XOR load type")
                elif cast_kind == "IntegralCast":
                    if not (
                        (child_type in _U32 and ty in _U64)
                        or (child_type in _U64 and ty in _U32)
                        or (child_type == "int" and ty in _U32)
                    ):
                        raise ValueError("unsupported XOR integer cast")
                else:
                    raise ValueError("unsupported XOR implicit cast")
            if kind == "CXXStaticCastExpr" and (
                current.get("castKind") != "NoOp" or ty not in _U32
            ):
                raise ValueError("unsupported XOR explicit cast")
            pending.append((children[0], False, depth + 1))
        elif kind == "DeclRefExpr" and not children:
            ref = current.get("referencedDecl", {})
            ident = ref.get("id")
            if (
                ident not in names
                or ref.get("name") != names[ident]
                or _type(ref) != ty
            ):
                raise ValueError("unknown or mistyped XOR AST declaration")
            values.append(names[ident])
        elif kind == "IntegerLiteral" and not children and ty == "int":
            value = current.get("value")
            if value not in ("2", "3"):
                raise ValueError("unexpected XOR literal")
            values.append(int(value))
        elif kind == "MemberExpr" and len(children) == 1:
            name = current.get("name")
            if name not in ("mask", "bits") or ty not in _U64 | _U32:
                raise ValueError("unexpected XOR geometry field")
            if (name == "mask" and ty not in _U64) or (
                name == "bits" and ty not in _U32
            ):
                raise ValueError("wrong XOR geometry type")
            pending.append((current, True, depth))
            pending.append((children[0], False, depth + 1))
        elif kind == "BinaryOperator" and len(children) == 2:
            opcode = current.get("opcode")
            if opcode not in ("+", "*", "^", "&", ">>", "/"):
                raise ValueError("unsupported XOR AST operator")
            operand_types = tuple(_type(child) for child in children)
            if opcode in ("*", "^", "&"):
                valid = ty in _U64 and all(item in _U64 for item in operand_types)
            elif opcode == ">>":
                valid = (
                    ty in _U64 and operand_types[0] in _U64 and operand_types[1] in _U32
                )
            elif opcode == "+":
                valid = (
                    ty in _U64 and all(item in _U64 for item in operand_types)
                ) or (ty == "int" and operand_types == ("int", "int"))
            else:
                valid = ty == "int" and operand_types == ("int", "int")
            if not valid:
                raise ValueError("wrong XOR arithmetic type")
            pending.append((current, True, depth))
            pending.append((children[1], False, depth + 1))
            pending.append((children[0], False, depth + 1))
        elif kind == "CallExpr" and len(children) == 2 and ty == "int":
            callee = children[0]
            nested = ast_children(callee)
            if (
                callee.get("kind") != "ImplicitCastExpr"
                or callee.get("castKind") != "FunctionToPointerDecay"
                or len(nested) != 1
                or nested[0].get("kind") != "DeclRefExpr"
                or nested[0].get("referencedDecl", {}).get("name") != "bit_width"
                or nested[0].get("referencedDecl", {}).get("type", {}).get("qualType")
                not in (
                    "int (unsigned long) noexcept",
                    "int (unsigned long long) noexcept",
                )
            ):
                raise ValueError("unsupported XOR extent call")
            pending.append((current, True, depth))
            pending.append((children[1], False, depth + 1))
        else:
            raise ValueError("unsupported XOR AST expression")
    if len(values) != 1:
        raise ValueError("invalid XOR expression result")
    return values[0]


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
        pending: list[tuple[object, bool, int]] = [(value, False, 0)]
        values: list[str] = []
        visited = 0
        while pending:
            current, complete, depth = pending.pop()
            visited += 1
            if visited > 256 or depth > 48:
                raise ValueError("XOR expression projection exceeds traversal budget")
            if complete:
                parts = cast(tuple[object, ...], current)
                if len(values) < 2:
                    raise ValueError("incomplete XOR expression projection")
                right = values.pop()
                left = values.pop()
                op = parts[0]
                if op in ("+", "*"):
                    values.append(f"(({left} {op} {right}) mod 2^64)")
                elif op in ("^", "&"):
                    symbol = "XOR" if op == "^" else "AND"
                    values.append(f"({left} {symbol} {right})")
                elif op == ">>":
                    values.append(f"({left} div 2^{right})")
                else:
                    raise ValueError("unsupported XOR expression projection")
                continue
            if isinstance(current, str):
                if current in expressions:
                    pending.append((expressions[current], False, depth + 1))
                else:
                    values.append(
                        {"bounds.mask": "mask", "bounds.bits": "bits"}.get(
                            current, current
                        )
                    )
                continue
            if not isinstance(current, tuple):
                raise ValueError("unsupported XOR expression projection")
            parts = cast(tuple[object, ...], current)
            if len(parts) != 3:
                raise ValueError("unsupported XOR expression projection")
            pending.append((parts, True, depth))
            pending.append((parts[2], False, depth + 1))
            pending.append((parts[1], False, depth + 1))
        if len(values) != 1:
            raise ValueError("invalid XOR expression projection")
        return values[0]

    return render(expressions["digits"]), f"({render(actual[1])} mod 2^32)"


def elaborate_octal_one_row_extent(tree: dict[str, Any]) -> str:
    """Project the checked extent field, conditional on std::bit_width semantics."""
    elaborate_octal_one_row(tree)
    nodes = ast_children(tree)
    names = {node["id"]: node["name"] for node in nodes[:5]}
    statements = ast_children(nodes[5])
    for statement in statements[:2]:
        declaration = ast_children(statement)[0]
        names[declaration["id"]] = declaration["name"]
    field = ast_children(ast_children(statements[2])[0])[2]
    expression = _expr(field, names)
    pending: list[tuple[object, bool]] = [(expression, False)]
    values: list[str] = []
    while pending:
        value, complete = pending.pop()
        if complete:
            operation = cast(tuple[object, ...], value)
            if operation[0] == "bit_width":
                values.append(f"(clang_xor_bit_width {values.pop()})")
            else:
                right = values.pop()
                left = values.pop()
                opcode = operation[0]
                if not isinstance(opcode, str):
                    raise ValueError("invalid XOR extent opcode")
                symbol = {"+": "+", "/": "div"}.get(opcode)
                if symbol is None:
                    raise ValueError("unsupported XOR extent operation")
                values.append(f"({left} {symbol} {right})")
        elif isinstance(value, str):
            if value != "digits":
                raise ValueError("unbound XOR extent variable")
            values.append(value)
        elif isinstance(value, int):
            values.append(str(value))
        elif isinstance(value, tuple):
            operation = cast(tuple[object, ...], value)
            if len(operation) not in (2, 3):
                raise ValueError("invalid XOR extent expression")
            pending.append((operation, True))
            pending.extend((arg, False) for arg in reversed(operation[1:]))
        else:
            raise ValueError("unsupported XOR extent expression")
    if len(values) != 1:
        raise ValueError("invalid XOR extent expression stack")
    return f"({values[0]} mod 2^32)"


def verify_octal_bit_width_qualification(tree: dict[str, Any], header: bytes) -> None:
    """Bind the typed width call to its exact qualified source tokens.

    This establishes which qualified C++ template was referenced, not the
    semantics of its standard-library implementation or compiler builtin.
    """
    elaborate_octal_one_row(tree)
    pending = [tree]
    references: list[dict[str, Any]] = []
    while pending:
        node = pending.pop()
        ref: object = node.get("referencedDecl")
        if node.get("kind") == "DeclRefExpr" and isinstance(ref, dict):
            fields = cast(dict[str, object], ref)
            if fields.get("name") == "bit_width":
                references.append(node)
        pending.extend(ast_children(node))
    if len(references) != 1:
        raise ValueError("expected one XOR bit-width call")
    call = references[0]
    found: object = call.get("foundReferencedDecl")
    if not isinstance(found, dict):
        raise ValueError("missing XOR bit-width template reference")
    template = cast(dict[str, object], found)
    if (
        template.get("kind") != "FunctionTemplateDecl"
        or template.get("name") != "bit_width"
        or not isinstance(template.get("id"), str)
    ):
        raise ValueError("invalid XOR bit-width template reference")
    source_range: object = call.get("range")
    if not isinstance(source_range, dict):
        raise ValueError("missing XOR bit-width source range")
    bounds = cast(dict[str, object], source_range)
    begin: object = bounds.get("begin")
    end: object = bounds.get("end")
    if not isinstance(begin, dict) or not isinstance(end, dict):
        raise ValueError("invalid XOR bit-width source range")
    begin_fields = cast(dict[str, object], begin)
    end_fields = cast(dict[str, object], end)
    first = begin_fields.get("offset")
    last = end_fields.get("offset")
    length = end_fields.get("tokLen")
    if (
        type(first) is not int
        or type(last) is not int
        or type(length) is not int
        or first < 0
        or last < first
        or length <= 0
        or last + length > len(header)
        or header[first : last + length] != b"std::bit_width"
    ):
        raise ValueError("XOR bit-width source qualification changed")
