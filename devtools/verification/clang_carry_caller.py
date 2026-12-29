"""Check the typed dense-wave remainder-two caller proposal.

This bounded syntax check does not prove digit bounds, C++ evaluation, or
physical source reachability. It is not a HOL theorem.
"""

from typing import Any

from devtools.verification.clang_carry_ast import ast_children, check_no_macro


def _expression(root: dict[str, Any]) -> object:
    pending: list[tuple[dict[str, Any], bool]] = [(root, False)]
    values: list[object] = []
    count = 0
    wrappers = {"ParenExpr", "ImplicitCastExpr", "CXXStaticCastExpr"}
    while pending:
        count += 1
        if count > 512:
            raise ValueError("caller expression budget exceeded")
        node, finish = pending.pop()
        kind = node.get("kind")
        children = ast_children(node)
        if finish:
            n = len(children)
            if n > len(values):
                raise ValueError("incomplete caller expression")
            args = tuple(values[-n:]) if n else ()
            if n:
                del values[-n:]
            if kind == "BinaryOperator":
                values.append((node.get("opcode"), *args))
            elif kind == "ConditionalOperator":
                values.append(("if", *args))
            elif kind in ("CallExpr", "CXXOperatorCallExpr"):
                values.append(("call", *args))
            elif kind == "CXXMemberCallExpr":
                values.append(("method", *args))
            elif kind == "MemberExpr":
                values.append(("member", node.get("name"), *args))
            elif kind == "UnaryOperator":
                values.append((node.get("opcode"), *args))
            else:
                raise ValueError("unsupported caller expression")
            continue
        if kind in wrappers:
            if (
                len(children) != 1
                or (
                    kind == "ImplicitCastExpr"
                    and node.get("castKind")
                    not in (
                        "LValueToRValue",
                        "IntegralCast",
                        "FunctionToPointerDecay",
                        "NoOp",
                    )
                )
                or (
                    kind == "CXXStaticCastExpr"
                    and (
                        node.get("castKind") != "NoOp"
                        or node.get("type", {}).get("qualType") != "uint8_t"
                    )
                )
            ):
                raise ValueError("unsupported caller cast")
            pending.append((children[0], False))
        elif kind == "DeclRefExpr" and not children:
            reference = node.get("referencedDecl", {})
            if reference.get("name") == "relative_cell" and (
                reference.get("kind") != "FunctionDecl"
                or reference.get("type", {}).get("qualType")
                != "int (int, int, int, int, int)"
            ):
                raise ValueError("wrong typed cell callee")
            values.append(reference.get("name"))
        elif kind == "IntegerLiteral" and not children:
            values.append(node.get("value"))
        elif kind in (
            "BinaryOperator",
            "ConditionalOperator",
            "CallExpr",
            "CXXOperatorCallExpr",
            "CXXMemberCallExpr",
            "MemberExpr",
            "UnaryOperator",
        ):
            pending.append((node, True))
            pending.extend((child, False) for child in reversed(children))
        else:
            raise ValueError("unsupported caller expression")
    if len(values) != 1:
        raise ValueError("invalid caller expression")
    return values[0]


def _declaration(node: dict[str, Any], name: str, typ: str) -> object:
    children = ast_children(node)
    if node.get("kind") != "DeclStmt" or len(children) != 1:
        raise ValueError("expected caller declaration")
    variable = children[0]
    children = ast_children(variable)
    if (
        variable.get("kind") != "VarDecl"
        or variable.get("name") != name
        or variable.get("type", {}).get("qualType") != typ
        or len(children) != 1
    ):
        raise ValueError("unexpected caller declaration")
    return _expression(children[0])


def _remainder_two(node: dict[str, Any]) -> bool:
    if node.get("kind") != "IfStmt" or not ast_children(node):
        return False
    try:
        return _expression(ast_children(node)[0]) == (">=", ("%", "ticks", "4"), "2")
    except ValueError:
        return False


def _raw_index(index: object) -> object:
    return ("call", "operator[]", "raw", index)


def check_dense_wave(tree: dict[str, Any]) -> dict[str, Any]:
    """Extract the checked source-shaped fragment for the physical even step."""
    if (
        tree.get("kind") != "FunctionDecl"
        or tree.get("name") != "dense_wave"
        or tree.get("loc", {}).get("file")
        != "src/number_compiler/kernels/native_reverse/reflected_multiply_engine.cpp"
    ):
        raise ValueError("unexpected dense-wave function")
    children = ast_children(tree)
    if (
        len(children) != 5
        or [child.get("name") for child in children[:4]]
        != ["seed", "multiplier", "ticks", "st"]
        or children[-1].get("kind") != "CompoundStmt"
    ):
        raise ValueError("unexpected dense-wave signature")
    statements = ast_children(children[-1])
    matches = [i for i, statement in enumerate(statements) if _remainder_two(statement)]
    if len(matches) != 1 or matches[0] < 2:
        raise ValueError("missing unique remainder-two branch")
    index = matches[0]
    radix, base = statements[index - 2 : index]
    if _declaration(radix, "physical_radix", "const int") != "10":
        raise ValueError("wrong decimal radix")
    literal = ast_children(radix)[0]
    literal_id = literal.get("id")
    if (
        literal.get("constexpr") is not True
        or not isinstance(literal_id, str)
        or not literal_id
        or ast_children(literal)[0].get("kind") != "IntegerLiteral"
    ):
        raise ValueError("expected literal decimal radix")
    if _declaration(base, "base", "const int") != ("/", "physical_radix", "multiplier"):
        raise ValueError("wrong radix quotient")
    quotient = ast_children(ast_children(base)[0])[0]
    numerator = ast_children(quotient)[0]
    if numerator.get("kind") == "ImplicitCastExpr":
        numerator = ast_children(numerator)[0]
    if (
        numerator.get("kind") != "DeclRefExpr"
        or numerator.get("referencedDecl", {}).get("id") != literal_id
    ):
        raise ValueError("wrong decimal radix binding")
    branch = statements[index]
    parts = ast_children(branch)
    if len(parts) < 2 or parts[1].get("kind") != "CompoundStmt":
        raise ValueError("wrong remainder-two body")
    block = ast_children(parts[1])
    loops = [item for item in block if item.get("kind") == "ForStmt"]
    if len(loops) != 1:
        raise ValueError("wrong physical fringe loop")
    loop_parts = ast_children(loops[0])
    if len(loop_parts) != 5 or loop_parts[-1].get("kind") != "CompoundStmt":
        raise ValueError("wrong loop structure")
    if (
        _declaration(loop_parts[0], "position", "size_t") != "0"
        or _expression(loop_parts[2])
        != ("<", "position", ("method", ("member", "size", "raw")))
        or _expression(loop_parts[3]) != ("++", "position")
    ):
        raise ValueError("wrong loop bounds")
    body = ast_children(loop_parts[-1])
    if len(body) != 6:
        raise ValueError("wrong fringe body")
    expected = (
        ("if", (">=", "position", "2"), _raw_index(("-", "position", "2")), "0"),
        ("if", (">=", "position", "1"), _raw_index(("-", "position", "1")), "0"),
        _raw_index("position"),
        (
            "call",
            "relative_cell",
            "multiplier",
            "base",
            "left_digit",
            "center_digit",
            "right_digit",
        ),
    )
    for item, name, expression in zip(
        body[:4],
        ("left_digit", "center_digit", "right_digit", "value"),
        expected,
        strict=True,
    ):
        if _declaration(item, name, "const int") != expression:
            raise ValueError("wrong physical inlet or cell call")
    target_store = (
        "=",
        ("call", "operator[]", "next", "position"),
        (
            "if",
            ("!=", ("%", "ticks", "2"), "0"),
            (
                "+",
                ("*", "multiplier", ("%", "value", "base")),
                ("/", "previous", "base"),
            ),
            "value",
        ),
    )
    if _expression(body[4]) != target_store or _expression(body[5]) != (
        "=",
        "previous",
        "value",
    ):
        raise ValueError("wrong physical output or odd step")
    before_loop = block[: block.index(loops[0])]
    if not any(
        item.get("kind") == "DeclStmt"
        and any(child.get("name") == "previous" for child in ast_children(item))
        and _declaration(item, "previous", "int") == "0"
        for item in before_loop
    ):
        raise ValueError("wrong previous initialization")
    fragment = {
        "kind": "FunctionDecl",
        "name": "dense_wave",
        "loc": tree["loc"],
        "inner": [
            *children[:4],
            {"kind": "CompoundStmt", "inner": [radix, base, branch]},
        ],
    }
    check_no_macro(fragment)
    return fragment
