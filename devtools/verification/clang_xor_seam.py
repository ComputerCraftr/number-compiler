"""Check a narrow source-issued XOR seam in the captured production AST.

This is a structural check, not a proof of the surrounding loops, compiler,
Python admission, or complete C++ semantics.
"""

from typing import Any, cast

from devtools.verification.clang_carry_ast import ast_children, check_no_macro


def ast_record(value: object) -> dict[str, Any]:
    if not isinstance(value, dict):
        raise ValueError("malformed XOR seam record")
    return cast(dict[str, Any], value)


def ast_kind(node: dict[str, Any], kind: str) -> list[dict[str, Any]]:
    if node.get("kind") != kind:
        raise ValueError(f"expected {kind} in XOR seam")
    return ast_children(node)


def ast_strip(node: dict[str, Any]) -> dict[str, Any]:
    allowed = {
        ("CXXStaticCastExpr", "NoOp", "int", "int"),
        ("ImplicitCastExpr", "IntegralCast", "int", "unsigned int"),
        ("ImplicitCastExpr", "IntegralCast", "size_type", "int"),
        ("ImplicitCastExpr", "IntegralCast", "unsigned int", "int"),
        ("ImplicitCastExpr", "LValueToRValue", "bool", "bool"),
        ("ImplicitCastExpr", "LValueToRValue", "RootRefine", "RootRefine"),
        ("ImplicitCastExpr", "LValueToRValue", "void *", "void *"),
        ("ImplicitCastExpr", "LValueToRValue", "std::uint64_t", "std::uint64_t"),
        ("ImplicitCastExpr", "LValueToRValue", "unsigned int", "const unsigned int"),
        ("ImplicitCastExpr", "LValueToRValue", "unsigned int", "unsigned int"),
        ("ImplicitCastExpr", "NoOp", "const Row", "Row"),
        ("ImplicitCastExpr", "NoOp", "const value_type", "value_type"),
        ("ImplicitCastExpr", "NoOp", "const xor_rational_query::Source", "Source"),
        (
            "ImplicitCastExpr",
            "FunctionToPointerDecay",
            "Row (*)(std::uint64_t, std::uint64_t, unsigned int, unsigned int, unsigned int)",
            "Row (std::uint64_t, std::uint64_t, unsigned int, unsigned int, unsigned int)",
        ),
    }
    while node.get("kind") in ("ImplicitCastExpr", "CXXStaticCastExpr", "ParenExpr"):
        children = ast_children(node)
        if len(children) != 1:
            raise ValueError("invalid XOR seam cast")
        child = children[0]
        output_type = node.get("type", {}).get("qualType")
        input_type = child.get("type", {}).get("qualType")
        conversion = (node.get("kind"), node.get("castKind"), output_type, input_type)
        if node.get("kind") == "ParenExpr":
            if output_type != input_type:
                raise ValueError("XOR seam parenthesis type changed")
        elif conversion not in allowed:
            raise ValueError("unsupported XOR seam cast")
        node = child
    return node


def ast_ref(node: dict[str, Any], name: str, ident: str) -> bool:
    node = ast_strip(node)
    ref = ast_record(node.get("referencedDecl", {}))
    return (
        node.get("kind") == "DeclRefExpr"
        and ref.get("name") == name
        and ref.get("id") == ident
    )


def ast_member(node: dict[str, Any], field: str, owner: str, ident: str) -> bool:
    node = ast_strip(node)
    children = ast_children(node)
    return (
        node.get("kind") == "MemberExpr"
        and node.get("name") == field
        and len(children) == 1
        and ast_ref(children[0], owner, ident)
    )


def _carry_member(node: dict[str, Any], field: str, owner: str, ident: str) -> bool:
    children = ast_children(node)
    return (
        node.get("kind") == "ImplicitCastExpr"
        and node.get("castKind") == "LValueToRValue"
        and node.get("type", {}).get("qualType") == "unsigned int"
        and len(children) == 1
        and children[0].get("type", {}).get("qualType") == "const unsigned int"
        and ast_member(children[0], field, owner, ident)
    )


def ast_literal(node: dict[str, Any], value: int) -> bool:
    node = ast_strip(node)
    return node.get("kind") == "IntegerLiteral" and node.get("value") == str(value)


def ast_returns_false(node: dict[str, Any]) -> bool:
    children = ast_kind(node, "CompoundStmt")
    if len(children) != 1:
        return False
    ret = ast_kind(children[0], "ReturnStmt")
    return (
        len(ret) == 1
        and ret[0].get("kind") == "CXXBoolLiteralExpr"
        and ret[0].get("value") is False
    )


def ast_declaration(node: dict[str, Any], name: str) -> dict[str, Any]:
    decls = ast_kind(node, "DeclStmt")
    matches = [d for d in decls if d.get("kind") == "VarDecl" and d.get("name") == name]
    if len(matches) != 1 or not isinstance(matches[0].get("id"), str):
        raise ValueError(f"missing XOR seam declaration {name}")
    return matches[0]


def ast_binary(
    node: dict[str, Any], opcode: str
) -> tuple[dict[str, Any], dict[str, Any]]:
    node = ast_strip(node)
    parts = ast_kind(node, "BinaryOperator")
    if node.get("opcode") != opcode or len(parts) != 2:
        raise ValueError("XOR seam operator changed")
    return parts[0], parts[1]


def _band_slot(node: dict[str, Any], out_id: str, index: int) -> bool:
    node = ast_strip(node)
    if node.get("kind") != "CXXOperatorCallExpr":
        return False
    parts = ast_children(node)
    return (
        len(parts) == 3
        and ast_member(parts[1], "bands", "out", out_id)
        and ast_literal(parts[2], index)
    )


def _source_field(node: dict[str, Any], source_id: str, name: str) -> bool:
    node = ast_strip(node)
    if node.get("kind") != "CXXMemberCallExpr":
        return False
    parts = ast_children(node)
    return (
        len(parts) == 1
        and parts[0].get("name") == name
        and len(ast_children(parts[0])) == 1
        and ast_ref(ast_children(parts[0])[0], "source", source_id)
    )


def _selected(node: dict[str, Any], source: bytes) -> list[dict[str, Any]]:
    node = ast_strip(node)
    children = ast_kind(node, "CallExpr")
    if len(children) != 6:
        raise ValueError("invalid selected call arity")
    target = ast_strip(children[0])
    ref = ast_record(target.get("referencedDecl", {}))
    if (
        target.get("kind") != "DeclRefExpr"
        or ref.get("name") != "selected"
        or ref.get("type", {}).get("qualType")
        != "Row (std::uint64_t, std::uint64_t, unsigned int, unsigned int, unsigned int)"
        or node.get("type", {}).get("qualType") != "Row"
    ):
        raise ValueError("selected call target changed")
    span = ast_record(target.get("range"))
    begin = ast_record(span.get("begin"))
    end = ast_record(span.get("end"))
    start, stop, length = begin.get("offset"), end.get("offset"), end.get("tokLen")
    if (
        not isinstance(start, int)
        or not isinstance(stop, int)
        or not isinstance(length, int)
        or not 0 <= start <= stop < stop + length <= len(source)
        or source[start : stop + length] != b"octal_word::selected"
    ):
        raise ValueError("selected qualification changed")
    return children[1:]


def _function(
    tree: dict[str, Any], kind: str, name: str
) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    signatures = {
        "issue_source": "bool (Source &, SourceQuery, Proposal &)",
        "band": "bool (BandRequest, Band &)",
        "resolve_inlet": "bool (ReadState &, BandRequest)",
        "select_output": "void (Band &, unsigned int) const",
        "populate_faces": "bool (ReadState &, BandRequest)",
    }
    if (
        tree.get("kind") != kind
        or tree.get("name") != name
        or tree.get("type", {}).get("qualType") != signatures.get(name)
    ):
        raise ValueError(f"invalid XOR {name} capture")
    children = ast_children(tree)
    params = [x for x in children if x.get("kind") == "ParmVarDecl"]
    body = [x for x in children if x.get("kind") == "CompoundStmt"]
    if len(body) != 1:
        raise ValueError(f"missing XOR {name} body")
    return params, body[0]


def _this_target(
    node: dict[str, Any], name: str, identity: object, *, is_const: bool = False
) -> bool:
    if (
        node.get("kind") != "MemberExpr"
        or node.get("name") != name
        or node.get("referencedMemberDecl") != identity
        or not node.get("isArrow")
    ):
        return False
    children = ast_children(node)
    if len(children) != 1:
        return False
    receiver = children[0]
    if is_const:
        cast_children = ast_children(receiver)
        if (
            receiver.get("kind") != "ImplicitCastExpr"
            or receiver.get("castKind") != "NoOp"
            or receiver.get("type", {}).get("qualType")
            != "const xor_rational_query::Source *"
            or len(cast_children) != 1
        ):
            return False
        receiver = cast_children[0]
    return (
        receiver.get("kind") == "CXXThisExpr"
        and receiver.get("type", {}).get("qualType") == "xor_rational_query::Source *"
    )


def _this_field(node: dict[str, Any], field: dict[str, Any], *, is_const: bool) -> bool:
    node = ast_strip(node)
    children = ast_children(node)
    expected = ("const " if is_const else "") + "xor_rational_query::Source *"
    return (
        node.get("kind") == "MemberExpr"
        and node.get("name") == "multiplier_"
        and node.get("referencedMemberDecl") == field.get("id")
        and node.get("isArrow") is True
        and len(children) == 1
        and children[0].get("kind") == "CXXThisExpr"
        and children[0].get("type", {}).get("qualType") == expected
    )


def _width_cast(node: dict[str, Any], source_id: str) -> bool:
    children = ast_children(node)
    if (
        node.get("kind") != "CXXStaticCastExpr"
        or node.get("type", {}).get("qualType") != "int"
        or node.get("castKind") != "NoOp"
        or len(children) != 1
    ):
        return False
    conversion = children[0]
    operands = ast_children(conversion)
    return (
        conversion.get("kind") == "ImplicitCastExpr"
        and conversion.get("castKind") == "IntegralCast"
        and conversion.get("type", {}).get("qualType") == "int"
        and len(operands) == 1
        and operands[0].get("type", {}).get("qualType") == "unsigned int"
        and _source_field(operands[0], source_id, "width")
    )


def _field_ids(
    record: dict[str, Any], name: str, fields: tuple[tuple[str, str], ...]
) -> dict[str, str]:
    if (
        record.get("kind") != "CXXRecordDecl"
        or record.get("name") != name
        or not record.get("completeDefinition")
    ):
        raise ValueError("XOR request type changed")
    actual = [node for node in ast_children(record) if node.get("kind") == "FieldDecl"]
    if [
        (node.get("name"), node.get("type", {}).get("qualType")) for node in actual
    ] != list(fields):
        raise ValueError("XOR request fields changed")
    check_no_macro(record)
    return {str(node["name"]): str(node["id"]) for node in actual}


def _request_copy(
    node: dict[str, Any],
    type_name: str,
    source_name: str,
    identity: str,
    *,
    make_const: bool,
) -> bool:
    expected_type = ("const " if make_const else "") + type_name
    if (
        node.get("kind") != "CXXConstructExpr"
        or node.get("type", {}).get("qualType") != expected_type
        or node.get("ctorType", {}).get("qualType")
        != f"void (const {type_name} &) noexcept"
        or node.get("constructionKind") != "complete"
    ):
        return False
    children = ast_children(node)
    if len(children) != 1:
        return False
    cast_node = children[0]
    cast_children = ast_children(cast_node)
    return (
        cast_node.get("kind") == "ImplicitCastExpr"
        and cast_node.get("castKind") == "NoOp"
        and cast_node.get("type", {}).get("qualType") == f"const {type_name}"
        and len(cast_children) == 1
        and ast_ref(cast_children[0], source_name, identity)
    )


def _bindings(
    statement: dict[str, Any],
    request_id: str,
    expected: tuple[str, ...],
    fields: dict[str, str],
) -> dict[str, str]:
    children = ast_kind(statement, "DeclStmt")
    if len(children) != 1 or children[0].get("kind") != "DecompositionDecl":
        raise ValueError("XOR request decomposition changed")
    decomposition = children[0]
    pieces = ast_children(decomposition)
    if len(pieces) != len(expected) + 1:
        raise ValueError("XOR request binding count changed")
    type_name = "SourceQuery" if len(expected) == 4 else "BandRequest"
    source_name = "query" if len(expected) == 4 else "request"
    if decomposition.get("type", {}).get(
        "qualType"
    ) != f"const {type_name}" or not _request_copy(
        pieces[0], type_name, source_name, request_id, make_const=True
    ):
        raise ValueError("XOR request source changed")
    result: dict[str, str] = {}
    for node, name in zip(pieces[1:], expected, strict=True):
        members = ast_children(node)
        if (
            node.get("kind") != "BindingDecl"
            or node.get("name") != name
            or len(members) != 1
        ):
            raise ValueError("XOR request binding changed")
        member = members[0]
        refs = ast_children(member)
        if (
            member.get("kind") != "MemberExpr"
            or member.get("name") != name
            or member.get("referencedMemberDecl") != fields.get(name)
            or len(refs) != 1
        ):
            raise ValueError("XOR request field changed")
        ref = ast_record(refs[0].get("referencedDecl", {}))
        if refs[0].get("kind") != "DeclRefExpr" or ref.get("id") != decomposition.get(
            "id"
        ):
            raise ValueError("XOR request field owner changed")
        result[name] = str(node["id"])
    check_no_macro(statement)
    return result


def verify_xor_seam(
    issue: dict[str, Any],
    band: dict[str, Any],
    source: bytes,
    *,
    resolve: dict[str, Any],
    selected: dict[str, Any],
    populate: dict[str, Any],
    projection: dict[str, Any],
    query_type: dict[str, Any],
    band_type: dict[str, Any],
    read_state: dict[str, Any],
    multiplier_field: dict[str, Any],
) -> None:
    """Validate source-band order, selected carry join and failure before publication."""
    query_fields = _field_ids(
        query_type,
        "SourceQuery",
        (
            ("high", "unsigned int"),
            ("fractional", "unsigned int"),
            ("max_tail", "unsigned int"),
            ("multiplier", "unsigned int"),
        ),
    )
    band_fields = _field_ids(
        band_type,
        "BandRequest",
        (("start", "int"), ("count", "unsigned int"), ("max_tail", "unsigned int")),
    )
    state_fields = _field_ids(
        read_state, "ReadState", (("out", "Band &"), ("carry", "unsigned int"))
    )
    if (
        multiplier_field.get("kind") != "FieldDecl"
        or multiplier_field.get("name") != "multiplier_"
        or multiplier_field.get("type", {}).get("qualType") != "unsigned int"
    ):
        raise ValueError("XOR multiplier field changed")
    check_no_macro(multiplier_field)
    params, body = _function(issue, "FunctionDecl", "issue_source")
    names = [p.get("name") for p in params]
    if names != ["source", "query", "out"]:
        raise ValueError("XOR issue_source parameters changed")
    ids = {str(p["name"]): str(p["id"]) for p in params}
    statements = ast_kind(body, "CompoundStmt")
    ids.update(
        _bindings(
            statements[0],
            ids["query"],
            ("high", "fractional", "max_tail", "multiplier"),
            query_fields,
        )
    )
    statements = statements[1:]
    kinds = [x.get("kind") for x in statements]
    expected = [
        "IfStmt",
        "CompoundAssignOperator",
        "IfStmt",
        "CompoundAssignOperator",
        "DeclStmt",
        "DeclStmt",
        "ForStmt",
        "IfStmt",
        "CompoundAssignOperator",
        "DeclStmt",
        "IfStmt",
        "DeclStmt",
        "IfStmt",
        "IfStmt",
        "CompoundAssignOperator",
        "BinaryOperator",
        "BinaryOperator",
        "ReturnStmt",
    ]
    if kinds != expected:
        raise ValueError("XOR issue_source guard order changed")
    for ordinal, counter in enumerate(("source_digits", "source_digit_divmods"), 15):
        assignment = statements[ordinal]
        check_no_macro(assignment)
        operands = ast_kind(assignment, "BinaryOperator")
        if (
            assignment.get("opcode") != "="
            or len(operands) != 2
            or any(
                part.get("type", {}).get("qualType") != "unsigned int"
                for part in operands
            )
            or not ast_member(operands[0], counter, "out", ids["out"])
            or not _source_field(operands[1], ids["source"], counter)
        ):
            raise ValueError("XOR source counter assignment changed")
    hi = ast_declaration(statements[4], "hi")
    width = ast_declaration(statements[9], "width")
    first = ast_declaration(statements[11], "first_band")
    if not (
        _band_slot(ast_children(hi)[0], ids["out"], 1)
        and _band_slot(ast_children(first)[0], ids["out"], 0)
        and _source_field(ast_children(width)[0], ids["source"], "width")
    ):
        raise ValueError("XOR seam source aliases changed")
    for index, band_index in ((0, 0), (2, 1)):
        parts = ast_kind(statements[index], "IfStmt")
        if len(parts) != 2 or not ast_returns_false(parts[1]):
            raise ValueError("XOR source band failure must return false")
        unary = ast_kind(parts[0], "UnaryOperator")
        if parts[0].get("opcode") != "!" or len(unary) != 1:
            raise ValueError("XOR source band guard changed")
        call = ast_kind(unary[0], "CXXMemberCallExpr")
        if (
            len(call) != 3
            or call[0].get("name") != "band"
            or call[0].get("referencedMemberDecl") != band.get("id")
            or not ast_ref(ast_children(call[0])[0], "source", ids["source"])
        ):
            raise ValueError("XOR source band call changed")
        request = ast_kind(call[1], "InitListExpr")
        if (
            call[1].get("type", {}).get("qualType") != "BandRequest"
            or len(request) != 3
            or not _band_slot(call[2], ids["out"], band_index)
            or not ast_ref(request[2], "max_tail", ids["max_tail"])
        ):
            raise ValueError("XOR source band destination changed")
        if band_index == 0:
            valid_args = ast_literal(request[0], 0) and ast_literal(request[1], 1)
        else:
            valid_args = _width_cast(request[0], ids["source"]) and ast_ref(
                request[1], "high", ids["high"]
            )
        if not valid_args:
            raise ValueError("XOR source band coordinates changed")
    if (
        projection.get("kind") != "VarDecl"
        or projection.get("name") != "max_projection_digits"
        or projection.get("type", {}).get("qualType") != "const unsigned int"
        or not projection.get("constexpr")
        or len(ast_children(projection)) != 1
        or not ast_literal(ast_children(projection)[0], 10)
    ):
        raise ValueError("XOR projection constant changed")
    check_no_macro(projection)
    outer = ast_kind(statements[10], "IfStmt")
    if len(outer) != 2 or not ast_returns_false(outer[1]):
        raise ValueError("XOR projection bound refusal changed")
    bound, zero_width = ast_binary(outer[0], "||")
    lhs, rhs = ast_binary(bound, ">")
    left_zero, right_one = ast_binary(zero_width, "&&")
    width_value, zero = ast_binary(left_zero, "==")
    sync_value, one = ast_binary(right_one, ">")
    if not (
        ast_member(lhs, "synchronized", "out", ids["out"])
        and ast_ref(rhs, "max_projection_digits", str(projection["id"]))
        and ast_ref(width_value, "width", str(width["id"]))
        and ast_literal(zero, 0)
        and ast_member(sync_value, "synchronized", "out", ids["out"])
        and ast_literal(one, 1)
    ):
        raise ValueError("XOR projection bound changed")
    branch = ast_kind(statements[12], "IfStmt")
    if len(branch) != 3:
        raise ValueError("XOR marker branch changed")
    branch_width, branch_zero = ast_binary(branch[0], "==")
    if not (
        ast_ref(branch_width, "width", str(width["id"])) and ast_literal(branch_zero, 0)
    ):
        raise ValueError("XOR physical marker branch changed")
    nonzero = ast_kind(branch[2], "CompoundStmt")
    if [x.get("kind") for x in nonzero] != [
        "IfStmt",
        "DeclStmt",
        "DeclStmt",
        "ForStmt",
        "DeclStmt",
        "IfStmt",
        "BinaryOperator",
        "UnaryOperator",
        "ForStmt",
    ]:
        raise ValueError("XOR nonzero marker guard order changed")
    if not ast_returns_false(ast_kind(nonzero[0], "IfStmt")[1]):
        raise ValueError("XOR bounds refusal changed")
    checks = ast_kind(nonzero[0], "IfStmt")
    left_check, right_check = ast_binary(checks[0], "||")
    width_check, product_size = ast_binary(left_check, ">")
    difference, fraction_size = ast_binary(right_check, ">")
    sync, sub_width = ast_binary(difference, "-")
    if not (
        ast_ref(width_check, "width", str(width["id"]))
        and ast_member(product_size, "product_size", "first_band", str(first["id"]))
        and ast_member(sync, "synchronized", "out", ids["out"])
        and ast_ref(sub_width, "width", str(width["id"]))
        and ast_member(fraction_size, "fraction_size", "first_band", str(first["id"]))
    ):
        raise ValueError("XOR seam source length bounds changed")
    row = ast_declaration(nonzero[4], "row")
    init = ast_children(row)
    if len(init) != 1:
        raise ValueError("XOR selected row initializer changed")
    args = _selected(init[0], source)
    local: dict[str, str] = {}
    for declaration in nonzero[1:3]:
        local.update(
            {
                str(x.get("name")): str(x.get("id"))
                for x in ast_kind(declaration, "DeclStmt")
            }
        )
    if not (
        ast_ref(args[0], "left", local.get("left", ""))
        and ast_ref(args[1], "right", local.get("right", ""))
        and ast_ref(args[2], "width", str(width["id"]))
        and ast_ref(args[3], "multiplier", ids["multiplier"])
        and ast_member(args[4], "incoming", "first_band", str(first["id"]))
    ):
        raise ValueError("XOR selected seam arguments changed")
    guard = ast_kind(nonzero[5], "IfStmt")
    if len(guard) != 2 or not ast_returns_false(guard[1]):
        raise ValueError("XOR seam mismatch must return false")
    compare = guard[0]
    sides = ast_kind(compare, "BinaryOperator")
    if (
        compare.get("opcode") != "!="
        or compare.get("type", {}).get("qualType") != "bool"
        or len(sides) != 2
        or not _carry_member(sides[0], "outlet", "row", str(row["id"]))
        or not _carry_member(sides[1], "incoming", "hi", str(hi["id"]))
    ):
        raise ValueError("XOR low/high inlet comparison changed")
    for guarded in (
        statements[0],
        statements[2],
        statements[10],
        nonzero[0],
        nonzero[4],
        nonzero[5],
    ):
        check_no_macro(guarded)
    band_params, band_body = _function(band, "CXXMethodDecl", "band")
    if [p.get("name") for p in band_params] != ["request", "out"]:
        raise ValueError("XOR band parameters changed")
    band_ids = {str(p["name"]): str(p["id"]) for p in band_params}
    band_statements = ast_kind(band_body, "CompoundStmt")
    if len(band_statements) != 13:
        raise ValueError("XOR band order changed")
    band_bindings = _bindings(
        band_statements[0],
        band_ids["request"],
        ("start", "count", "max_tail"),
        band_fields,
    )
    state = ast_declaration(band_statements[8], "state")
    state_init = ast_kind(ast_children(state)[0], "InitListExpr")
    if (
        len(state_init) != 2
        or not ast_ref(state_init[0], "out", band_ids["out"])
        or not ast_literal(state_init[1], 0)
    ):
        raise ValueError("XOR band read state changed")
    # The called methods and their bodies come from one namespace AST; IDs
    # must bind these calls to the declarations we validate below.
    guard = ast_kind(band_statements[9], "IfStmt")
    if len(guard) != 2 or not ast_returns_false(guard[1]):
        raise ValueError("XOR band failure must refuse")
    first_call, second_call = ast_binary(guard[0], "||")
    for expression, declaration, name in (
        (first_call, resolve, "resolve_inlet"),
        (second_call, populate, "populate_faces"),
    ):
        negated = ast_kind(expression, "UnaryOperator")
        if expression.get("opcode") != "!" or len(negated) != 1:
            raise ValueError("XOR band helper guard changed")
        call = ast_kind(negated[0], "CXXMemberCallExpr")
        if len(call) != 3 or not _this_target(call[0], name, declaration.get("id")):
            raise ValueError("XOR band helper target changed")
        if not ast_ref(call[1], "state", str(state["id"])):
            raise ValueError("XOR band helper state changed")
        if not _request_copy(
            call[2], "BandRequest", "request", band_ids["request"], make_const=False
        ):
            raise ValueError("XOR band helper request changed")
    select_call = ast_kind(band_statements[10], "CXXMemberCallExpr")
    if (
        len(select_call) != 3
        or not _this_target(
            select_call[0], "select_output", selected.get("id"), is_const=True
        )
        or not ast_ref(select_call[1], "out", band_ids["out"])
        or not ast_ref(select_call[2], "count", band_bindings["count"])
    ):
        raise ValueError("XOR selected output call changed")
    for statement in (
        band_statements[0],
        band_statements[8],
        band_statements[9],
        band_statements[10],
    ):
        check_no_macro(statement)
    populate_params, populate_body = _function(
        populate, "CXXMethodDecl", "populate_faces"
    )
    if [p.get("name") for p in populate_params] != ["state", "request"]:
        raise ValueError("XOR face helper parameters changed")
    check_no_macro(populate_body)
    resolve_params, resolve_body = _function(resolve, "CXXMethodDecl", "resolve_inlet")
    if [p.get("name") for p in resolve_params] != ["state", "request"]:
        raise ValueError("XOR carry helper parameters changed")
    resolve_ids = {str(p["name"]): str(p["id"]) for p in resolve_params}
    resolve_statements = ast_kind(resolve_body, "CompoundStmt")
    if len(resolve_statements) != 8 or resolve_statements[6].get("kind") != "ForStmt":
        raise ValueError("XOR carry resolution loop changed")
    out_alias = ast_declaration(resolve_statements[0], "out")
    if (
        not ast_member(ast_children(out_alias)[0], "out", "state", resolve_ids["state"])
        or ast_children(out_alias)[0].get("referencedMemberDecl") != state_fields["out"]
    ):
        raise ValueError("XOR carry output alias changed")
    _bindings(
        resolve_statements[1],
        resolve_ids["request"],
        ("start", "count", "max_tail"),
        band_fields,
    )
    band_ids = {"out": str(out_alias["id"])}
    prefix = ast_declaration(resolve_statements[3], "prefix")
    denominator = ast_declaration(resolve_statements[4], "denominator")
    resolved = ast_declaration(resolve_statements[5], "resolved")
    scan = ast_kind(ast_children(resolve_statements[6])[-1], "CompoundStmt")
    if len(scan) != 9:
        raise ValueError("XOR carry resolution loop changed")
    low, high = ast_declaration(scan[6], "low"), ast_declaration(scan[7], "high")
    for decl, extra in ((low, False), (high, True)):
        quotient, denom = ast_binary(ast_children(decl)[0], "/")
        multiplier, argument = ast_binary(quotient, "*")
        multiplier = ast_strip(multiplier)
        if not _this_field(multiplier, multiplier_field, is_const=False):
            raise ValueError("XOR carry multiplier changed")
        if extra:
            argument, one = ast_binary(argument, "+")
            if not ast_literal(one, 1):
                raise ValueError("XOR carry upper endpoint changed")
        if not (
            ast_ref(argument, "prefix", str(prefix["id"]))
            and ast_ref(denom, "denominator", str(denominator["id"]))
        ):
            raise ValueError("XOR carry interval changed")
    resolution = ast_kind(scan[8], "IfStmt")
    if len(resolution) != 2:
        raise ValueError("XOR carry equality guard changed")
    left, right = ast_binary(resolution[0], "==")
    actions = ast_kind(resolution[1], "CompoundStmt")
    if not (
        ast_ref(left, "low", str(low["id"]))
        and ast_ref(right, "high", str(high["id"]))
        and [v.get("kind") for v in actions]
        == ["BinaryOperator", "BinaryOperator", "BreakStmt"]
    ):
        raise ValueError("XOR carry equality guard changed")
    target, value = ast_binary(actions[0], "=")
    if not (
        ast_member(target, "incoming", "out", band_ids["out"])
        and ast_ref(value, "low", str(low["id"]))
    ):
        raise ValueError("XOR resolved incoming carry changed")
    target, value = ast_binary(actions[1], "=")
    if not (
        ast_ref(target, "resolved", str(resolved["id"]))
        and value.get("kind") == "CXXBoolLiteralExpr"
        and value.get("value") is True
    ):
        raise ValueError("XOR resolution flag changed")
    returned = ast_kind(resolve_statements[7], "ReturnStmt")
    if len(returned) != 1 or not ast_ref(returned[0], "resolved", str(resolved["id"])):
        raise ValueError("XOR unresolved carry guard changed")
    for statement in (scan[6], scan[7], scan[8], resolve_statements[7]):
        check_no_macro(statement)
    selected_params, selected_body = _function(
        selected, "CXXMethodDecl", "select_output"
    )
    if [p.get("name") for p in selected_params] != ["out", "count"]:
        raise ValueError("XOR select output parameters changed")
    band_ids = {str(p["name"]): str(p["id"]) for p in selected_params}
    selected_statements = ast_kind(selected_body, "CompoundStmt")
    if len(selected_statements) != 2 or selected_statements[1].get("kind") != "ForStmt":
        raise ValueError("XOR band chunk loop changed")
    loop_parts = ast_children(selected_statements[1])
    loop_body = ast_kind(loop_parts[-1], "CompoundStmt")
    if [x.get("kind") for x in loop_body] != [
        "DeclStmt",
        "DeclStmt",
        "DeclStmt",
        "ForStmt",
        "DeclStmt",
        "BinaryOperator",
        "UnaryOperator",
        "ForStmt",
    ]:
        raise ValueError("XOR band selected order changed")
    band_row = ast_declaration(loop_body[4], "row")
    band_init = ast_children(band_row)
    if len(band_init) != 1:
        raise ValueError("XOR band selected row changed")
    band_args = _selected(band_init[0], source)
    band_locals: dict[str, str] = {}
    for statement in loop_body[1:3]:
        band_locals.update(
            {
                str(x.get("name")): str(x.get("id"))
                for x in ast_kind(statement, "DeclStmt")
            }
        )
    length = ast_declaration(loop_body[0], "length")
    inlet = ast_declaration(selected_statements[0], "inlet")
    if not (
        ast_member(ast_children(inlet)[0], "incoming", "out", band_ids["out"])
        and ast_ref(band_args[0], "left", band_locals.get("left", ""))
        and ast_ref(band_args[1], "right", band_locals.get("right", ""))
        and ast_ref(band_args[2], "length", str(length["id"]))
        and _this_field(band_args[3], multiplier_field, is_const=True)
        and ast_ref(band_args[4], "inlet", str(inlet["id"]))
    ):
        raise ValueError("XOR band selected arguments changed")
    update = loop_body[5]
    operands = ast_kind(update, "BinaryOperator")
    if (
        update.get("opcode") != "="
        or len(operands) != 2
        or not ast_ref(operands[0], "inlet", str(inlet["id"]))
        or not ast_member(operands[1], "outlet", "row", str(band_row["id"]))
    ):
        raise ValueError("XOR band carry update changed")
    check_no_macro(loop_body[4])
    check_no_macro(loop_body[5])
