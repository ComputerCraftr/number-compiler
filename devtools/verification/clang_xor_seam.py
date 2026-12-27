"""Check a narrow source-issued XOR seam in the captured production AST.

This is a structural check, not a proof of the surrounding loops, compiler,
Python admission, or complete C++ semantics.
"""

from typing import Any, cast

from devtools.verification.clang_carry_ast import ast_children, check_no_macro


def _record(value: object) -> dict[str, Any]:
    if not isinstance(value, dict):
        raise ValueError("malformed XOR seam record")
    return cast(dict[str, Any], value)


def _kind(node: dict[str, Any], kind: str) -> list[dict[str, Any]]:
    if node.get("kind") != kind:
        raise ValueError(f"expected {kind} in XOR seam")
    return ast_children(node)


def _strip(node: dict[str, Any]) -> dict[str, Any]:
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


def _ref(node: dict[str, Any], name: str, ident: str) -> bool:
    node = _strip(node)
    ref = _record(node.get("referencedDecl", {}))
    return (
        node.get("kind") == "DeclRefExpr"
        and ref.get("name") == name
        and ref.get("id") == ident
    )


def _member(node: dict[str, Any], field: str, owner: str, ident: str) -> bool:
    node = _strip(node)
    children = ast_children(node)
    return (
        node.get("kind") == "MemberExpr"
        and node.get("name") == field
        and len(children) == 1
        and _ref(children[0], owner, ident)
    )


def _carry_member(node: dict[str, Any], field: str, owner: str, ident: str) -> bool:
    children = ast_children(node)
    return (
        node.get("kind") == "ImplicitCastExpr"
        and node.get("castKind") == "LValueToRValue"
        and node.get("type", {}).get("qualType") == "unsigned int"
        and len(children) == 1
        and children[0].get("type", {}).get("qualType") == "const unsigned int"
        and _member(children[0], field, owner, ident)
    )


def _literal(node: dict[str, Any], value: int) -> bool:
    node = _strip(node)
    return node.get("kind") == "IntegerLiteral" and node.get("value") == str(value)


def _returns_false(node: dict[str, Any]) -> bool:
    children = _kind(node, "CompoundStmt")
    if len(children) != 1:
        return False
    ret = _kind(children[0], "ReturnStmt")
    return (
        len(ret) == 1
        and ret[0].get("kind") == "CXXBoolLiteralExpr"
        and ret[0].get("value") is False
    )


def _declaration(node: dict[str, Any], name: str) -> dict[str, Any]:
    decls = _kind(node, "DeclStmt")
    matches = [d for d in decls if d.get("kind") == "VarDecl" and d.get("name") == name]
    if len(matches) != 1 or not isinstance(matches[0].get("id"), str):
        raise ValueError(f"missing XOR seam declaration {name}")
    return matches[0]


def _binary(node: dict[str, Any], opcode: str) -> tuple[dict[str, Any], dict[str, Any]]:
    node = _strip(node)
    parts = _kind(node, "BinaryOperator")
    if node.get("opcode") != opcode or len(parts) != 2:
        raise ValueError("XOR seam operator changed")
    return parts[0], parts[1]


def _band_slot(node: dict[str, Any], out_id: str, index: int) -> bool:
    node = _strip(node)
    if node.get("kind") != "CXXOperatorCallExpr":
        return False
    parts = ast_children(node)
    return (
        len(parts) == 3
        and _member(parts[1], "bands", "out", out_id)
        and _literal(parts[2], index)
    )


def _source_field(node: dict[str, Any], source_id: str, name: str) -> bool:
    node = _strip(node)
    if node.get("kind") != "CXXMemberCallExpr":
        return False
    parts = ast_children(node)
    return (
        len(parts) == 1
        and parts[0].get("name") == name
        and len(ast_children(parts[0])) == 1
        and _ref(ast_children(parts[0])[0], "source", source_id)
    )


def _selected(node: dict[str, Any], source: bytes) -> list[dict[str, Any]]:
    node = _strip(node)
    children = _kind(node, "CallExpr")
    if len(children) != 6:
        raise ValueError("invalid selected call arity")
    target = _strip(children[0])
    ref = _record(target.get("referencedDecl", {}))
    if (
        target.get("kind") != "DeclRefExpr"
        or ref.get("name") != "selected"
        or ref.get("type", {}).get("qualType")
        != "Row (std::uint64_t, std::uint64_t, unsigned int, unsigned int, unsigned int)"
        or node.get("type", {}).get("qualType") != "Row"
    ):
        raise ValueError("selected call target changed")
    span = _record(target.get("range"))
    begin = _record(span.get("begin"))
    end = _record(span.get("end"))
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
        "issue_source": "bool (Source &, unsigned int, unsigned int, unsigned int, unsigned int, Proposal &)",
        "band": "bool (int, unsigned int, unsigned int, Band &)",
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


def verify_xor_seam(issue: dict[str, Any], band: dict[str, Any], source: bytes) -> None:
    """Validate source-band order, selected carry join and failure before publication."""
    params, body = _function(issue, "FunctionDecl", "issue_source")
    names = [p.get("name") for p in params]
    if names != ["source", "high", "fractional", "max_tail", "multiplier", "out"]:
        raise ValueError("XOR issue_source parameters changed")
    ids = {str(p["name"]): str(p["id"]) for p in params}
    statements = _kind(body, "CompoundStmt")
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
        operands = _kind(assignment, "BinaryOperator")
        if (
            assignment.get("opcode") != "="
            or len(operands) != 2
            or any(
                part.get("type", {}).get("qualType") != "unsigned int"
                for part in operands
            )
            or not _member(operands[0], counter, "out", ids["out"])
            or not _source_field(operands[1], ids["source"], counter)
        ):
            raise ValueError("XOR source counter assignment changed")
    hi = _declaration(statements[4], "hi")
    width = _declaration(statements[9], "width")
    first = _declaration(statements[11], "first_band")
    if not (
        _band_slot(ast_children(hi)[0], ids["out"], 1)
        and _band_slot(ast_children(first)[0], ids["out"], 0)
        and _source_field(ast_children(width)[0], ids["source"], "width")
    ):
        raise ValueError("XOR seam source aliases changed")
    for index, band_index in ((0, 0), (2, 1)):
        parts = _kind(statements[index], "IfStmt")
        if len(parts) != 2 or not _returns_false(parts[1]):
            raise ValueError("XOR source band failure must return false")
        unary = _kind(parts[0], "UnaryOperator")
        if parts[0].get("opcode") != "!" or len(unary) != 1:
            raise ValueError("XOR source band guard changed")
        call = _kind(unary[0], "CXXMemberCallExpr")
        if (
            len(call) != 5
            or call[0].get("name") != "band"
            or not _ref(ast_children(call[0])[0], "source", ids["source"])
        ):
            raise ValueError("XOR source band call changed")
        if not _band_slot(call[4], ids["out"], band_index) or not _ref(
            call[3], "max_tail", ids["max_tail"]
        ):
            raise ValueError("XOR source band destination changed")
        if band_index == 0:
            valid_args = _literal(call[1], 0) and _literal(call[2], 1)
        else:
            valid_args = _source_field(call[1], ids["source"], "width") and _ref(
                call[2], "high", ids["high"]
            )
        if not valid_args:
            raise ValueError("XOR source band coordinates changed")
    outer = _kind(statements[10], "IfStmt")
    if len(outer) != 2 or not _returns_false(outer[1]):
        raise ValueError("XOR projection bound refusal changed")
    bound, zero_width = _binary(outer[0], "||")
    lhs, rhs = _binary(bound, ">")
    left_zero, right_one = _binary(zero_width, "&&")
    width_value, zero = _binary(left_zero, "==")
    sync_value, one = _binary(right_one, ">")
    if not (
        _member(lhs, "synchronized", "out", ids["out"])
        and _literal(rhs, 10)
        and _ref(width_value, "width", str(width["id"]))
        and _literal(zero, 0)
        and _member(sync_value, "synchronized", "out", ids["out"])
        and _literal(one, 1)
    ):
        raise ValueError("XOR projection bound changed")
    branch = _kind(statements[12], "IfStmt")
    if len(branch) != 3:
        raise ValueError("XOR marker branch changed")
    branch_width, branch_zero = _binary(branch[0], "==")
    if not (_ref(branch_width, "width", str(width["id"])) and _literal(branch_zero, 0)):
        raise ValueError("XOR physical marker branch changed")
    nonzero = _kind(branch[2], "CompoundStmt")
    if [x.get("kind") for x in nonzero] != [
        "IfStmt",
        "DeclStmt",
        "ForStmt",
        "DeclStmt",
        "IfStmt",
        "BinaryOperator",
        "UnaryOperator",
        "ForStmt",
    ]:
        raise ValueError("XOR nonzero marker guard order changed")
    if not _returns_false(_kind(nonzero[0], "IfStmt")[1]):
        raise ValueError("XOR bounds refusal changed")
    checks = _kind(nonzero[0], "IfStmt")
    left_check, right_check = _binary(checks[0], "||")
    width_check, product_size = _binary(left_check, ">")
    difference, fraction_size = _binary(right_check, ">")
    sync, sub_width = _binary(difference, "-")
    if not (
        _ref(width_check, "width", str(width["id"]))
        and _member(product_size, "product_size", "first_band", str(first["id"]))
        and _member(sync, "synchronized", "out", ids["out"])
        and _ref(sub_width, "width", str(width["id"]))
        and _member(fraction_size, "fraction_size", "first_band", str(first["id"]))
    ):
        raise ValueError("XOR seam source length bounds changed")
    row = _declaration(nonzero[3], "row")
    init = ast_children(row)
    if len(init) != 1:
        raise ValueError("XOR selected row initializer changed")
    args = _selected(init[0], source)
    vars_decl = _kind(nonzero[1], "DeclStmt")
    local = {str(x.get("name")): str(x.get("id")) for x in vars_decl}
    if not (
        _ref(args[0], "left", local.get("left", ""))
        and _ref(args[1], "right", local.get("right", ""))
        and _ref(args[2], "width", str(width["id"]))
        and _ref(args[3], "multiplier", ids["multiplier"])
        and _member(args[4], "incoming", "first_band", str(first["id"]))
    ):
        raise ValueError("XOR selected seam arguments changed")
    guard = _kind(nonzero[4], "IfStmt")
    if len(guard) != 2 or not _returns_false(guard[1]):
        raise ValueError("XOR seam mismatch must return false")
    compare = guard[0]
    sides = _kind(compare, "BinaryOperator")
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
        nonzero[3],
        nonzero[4],
    ):
        check_no_macro(guarded)
    band_params, band_body = _function(band, "CXXMethodDecl", "band")
    if [p.get("name") for p in band_params] != ["start", "count", "max_tail", "out"]:
        raise ValueError("XOR band parameters changed")
    band_ids = {str(p["name"]): str(p["id"]) for p in band_params}
    band_statements = _kind(band_body, "CompoundStmt")
    if len(band_statements) != 18 or band_statements[15].get("kind") != "ForStmt":
        raise ValueError("XOR band chunk loop changed")
    prefix = _declaration(band_statements[9], "prefix")
    denominator = _declaration(band_statements[9], "denominator")
    resolved = _declaration(band_statements[10], "resolved")
    scan = _kind(ast_children(band_statements[11])[-1], "CompoundStmt")
    if len(scan) != 9:
        raise ValueError("XOR carry resolution loop changed")
    low, high = _declaration(scan[6], "low"), _declaration(scan[7], "high")
    for decl, extra in ((low, False), (high, True)):
        quotient, denom = _binary(ast_children(decl)[0], "/")
        multiplier, argument = _binary(quotient, "*")
        multiplier = _strip(multiplier)
        if (
            multiplier.get("kind") != "MemberExpr"
            or multiplier.get("name") != "multiplier_"
        ):
            raise ValueError("XOR carry multiplier changed")
        if extra:
            argument, one = _binary(argument, "+")
            if not _literal(one, 1):
                raise ValueError("XOR carry upper endpoint changed")
        if not (
            _ref(argument, "prefix", str(prefix["id"]))
            and _ref(denom, "denominator", str(denominator["id"]))
        ):
            raise ValueError("XOR carry interval changed")
    resolution = _kind(scan[8], "IfStmt")
    if len(resolution) != 2:
        raise ValueError("XOR carry equality guard changed")
    left, right = _binary(resolution[0], "==")
    actions = _kind(resolution[1], "CompoundStmt")
    if not (
        _ref(left, "low", str(low["id"]))
        and _ref(right, "high", str(high["id"]))
        and [v.get("kind") for v in actions]
        == ["BinaryOperator", "BinaryOperator", "BreakStmt"]
    ):
        raise ValueError("XOR carry equality guard changed")
    target, value = _binary(actions[0], "=")
    if not (
        _member(target, "incoming", "out", band_ids["out"])
        and _ref(value, "low", str(low["id"]))
    ):
        raise ValueError("XOR resolved incoming carry changed")
    target, value = _binary(actions[1], "=")
    if not (
        _ref(target, "resolved", str(resolved["id"]))
        and value.get("kind") == "CXXBoolLiteralExpr"
        and value.get("value") is True
    ):
        raise ValueError("XOR resolution flag changed")
    unresolved = _kind(band_statements[12], "IfStmt")
    if len(unresolved) != 2 or not _returns_false(unresolved[1]):
        raise ValueError("XOR unresolved carry must refuse")
    negation = _kind(unresolved[0], "UnaryOperator")
    if (
        unresolved[0].get("opcode") != "!"
        or len(negation) != 1
        or not _ref(negation[0], "resolved", str(resolved["id"]))
    ):
        raise ValueError("XOR unresolved carry guard changed")
    check_no_macro(scan[6])
    check_no_macro(scan[7])
    check_no_macro(scan[8])
    check_no_macro(band_statements[12])
    loop_parts = ast_children(band_statements[15])
    loop_body = _kind(loop_parts[-1], "CompoundStmt")
    if [x.get("kind") for x in loop_body] != [
        "DeclStmt",
        "DeclStmt",
        "ForStmt",
        "DeclStmt",
        "BinaryOperator",
        "UnaryOperator",
        "ForStmt",
    ]:
        raise ValueError("XOR band selected order changed")
    band_row = _declaration(loop_body[3], "row")
    band_init = ast_children(band_row)
    if len(band_init) != 1:
        raise ValueError("XOR band selected row changed")
    band_args = _selected(band_init[0], source)
    band_locals = {
        str(x.get("name")): str(x.get("id")) for x in _kind(loop_body[1], "DeclStmt")
    }
    length = _declaration(loop_body[0], "length")
    inlet = _declaration(band_statements[14], "inlet")
    if not (
        _member(ast_children(inlet)[0], "incoming", "out", band_ids["out"])
        and _ref(band_args[0], "left", band_locals.get("left", ""))
        and _ref(band_args[1], "right", band_locals.get("right", ""))
        and _ref(band_args[2], "length", str(length["id"]))
        and _strip(band_args[3]).get("kind") == "MemberExpr"
        and _strip(band_args[3]).get("name") == "multiplier_"
        and _ref(band_args[4], "inlet", str(inlet["id"]))
    ):
        raise ValueError("XOR band selected arguments changed")
    update = loop_body[4]
    operands = _kind(update, "BinaryOperator")
    if (
        update.get("opcode") != "="
        or len(operands) != 2
        or not _ref(operands[0], "inlet", str(inlet["id"]))
        or not _member(operands[1], "outlet", "row", str(band_row["id"]))
    ):
        raise ValueError("XOR band carry update changed")
    check_no_macro(loop_body[3])
    check_no_macro(loop_body[4])


def verify_xor_entry_capture(entry: dict[str, Any]) -> None:
    """Check declaration identities and constants, not execution semantics."""
    constants = {"max_band": 24, "max_whole": 5, "max_lower": 8}
    if set(entry) != {
        *constants,
        "issue",
        "issue_root",
        "set_whole",
        "rational_ctor",
        "root_ctor",
    }:
        raise ValueError("XOR entry capture declarations changed")
    _verify_entry_constructors(entry)
    for name, value in constants.items():
        node = _record(entry[name])
        children = ast_children(node)
        if not (
            node.get("kind") == "VarDecl"
            and node.get("name") == name
            and node.get("constexpr") is True
            and node.get("type", {}).get("qualType") == "const unsigned int"
            and len(children) == 1
            and children[0].get("kind") == "ImplicitCastExpr"
            and children[0].get("castKind") == "IntegralCast"
            and children[0].get("type", {}).get("qualType") == "const unsigned int"
            and len(ast_children(children[0])) == 1
            and _literal(ast_children(children[0])[0], value)
        ):
            raise ValueError(f"XOR entry constant changed: {name}")
        check_no_macro(node)
    signatures = {
        "issue": "bool (unsigned int, unsigned int, unsigned int, unsigned int, unsigned int, unsigned int, Proposal &)",
        "issue_root": "bool (unsigned int, unsigned int, unsigned int, unsigned int, unsigned int, unsigned int, unsigned int, RootRefine, void *, Proposal &)",
        "set_whole": "void ()",
    }
    for name, signature in signatures.items():
        node = _record(entry[name])
        kind = "CXXMethodDecl" if name == "set_whole" else "FunctionDecl"
        body = [x for x in ast_children(node) if x.get("kind") == "CompoundStmt"]
        if not (
            node.get("kind") == kind
            and node.get("name") == name
            and node.get("type", {}).get("qualType") == signature
            and len(body) == 1
        ):
            raise ValueError(f"XOR entry declaration changed: {name}")
        check_no_macro(node)
        statements = ast_children(body[0])
        if name == "set_whole":
            if [x.get("kind") for x in statements] != ["DeclStmt", "WhileStmt"]:
                raise ValueError("XOR set_whole body changed")
            _verify_set_whole(statements)
            continue
        if [x.get("kind") for x in statements] != ["IfStmt", "DeclStmt", "ReturnStmt"]:
            raise ValueError(f"XOR entry body changed: {name}")
        guard = ast_children(statements[0])
        if len(guard) != 2 or not _returns_false(guard[1]):
            raise ValueError(f"XOR entry refusal changed: {name}")
        returned = ast_children(statements[2])
        if len(returned) != 1 or returned[0].get("kind") != "CallExpr":
            raise ValueError(f"XOR entry call changed: {name}")
        call = ast_children(returned[0])
        fn = call[0] if call else {}
        targets = ast_children(fn)
        target = targets[0] if len(targets) == 1 else {}
        if (
            len(call) != 7
            or fn.get("kind") != "ImplicitCastExpr"
            or fn.get("castKind") != "FunctionToPointerDecay"
            or target.get("kind") != "DeclRefExpr"
            or target.get("referencedDecl", {}).get("name") != "issue_source"
            or target.get("type", {}).get("qualType")
            != "bool (Source &, unsigned int, unsigned int, unsigned int, unsigned int, Proposal &)"
        ):
            raise ValueError(f"XOR entry call changed: {name}")
        params = {
            str(x.get("name")): str(x.get("id"))
            for x in ast_children(node)
            if x.get("kind") == "ParmVarDecl"
        }
        if _entry_guard_term(guard[0], params) != _entry_guard_expected(name):
            raise ValueError(f"XOR entry guard changed: {name}")
        source = _declaration(statements[1], "source")
        ids = {"source": str(source["id"]), **params}
        constructor = ast_children(source)
        expected_source: tuple[str, ...] = ("numerator", "denominator", "multiplier")
        expected_type = "void (unsigned int, unsigned int, unsigned int)"
        if name == "issue_root":
            expected_source += ("whole", "refine", "context")
            expected_type = "void (unsigned int, unsigned int, unsigned int, unsigned int, RootRefine, void *)"
        if (
            len(constructor) != 1
            or constructor[0].get("kind") != "CXXConstructExpr"
            or constructor[0].get("ctorType", {}).get("qualType") != expected_type
        ):
            raise ValueError(f"XOR entry source constructor changed: {name}")
        source_args = ast_children(constructor[0])
        if len(source_args) != (6 if name == "issue_root" else 3):
            raise ValueError(f"XOR entry source constructor arguments changed: {name}")
        for argument, expected in zip(source_args, expected_source, strict=True):
            if expected not in ids or not _ref(argument, expected, ids[expected]):
                raise ValueError(f"XOR entry source input changed: {name}")
        for argument, expected in zip(
            call[1:],
            ("source", "high", "fractional", "max_tail", "multiplier", "out"),
            strict=True,
        ):
            if expected not in ids or not _ref(argument, expected, ids[expected]):
                raise ValueError(f"XOR entry call argument changed: {name}")


def _entry_guard_term(root: dict[str, Any], params: dict[str, str]) -> object:
    """Read the supported typed entry guard as a checked structural term."""
    pending = [(root, False)]
    values: list[object] = []
    while pending:
        if len(pending) + len(values) > 256:
            raise ValueError("XOR entry guard exceeds budget")
        node, done = pending.pop()
        kind = node.get("kind")
        children = ast_children(node)
        if done:
            right = values.pop()
            left = values.pop()
            values.append((node.get("opcode"), left, right))
        elif kind == "BinaryOperator":
            if len(children) != 2 or node.get("opcode") not in (
                "||",
                "&&",
                "==",
                "!=",
                ">",
                "<=",
                "%",
            ):
                raise ValueError("unsupported XOR entry guard operator")
            pending.extend(((node, True), (children[1], False), (children[0], False)))
        elif kind in ("ImplicitCastExpr", "ParenExpr"):
            if len(children) != 1:
                raise ValueError("unsupported XOR entry guard cast")
            if kind == "ImplicitCastExpr":
                conversion = (
                    node.get("castKind"),
                    node.get("type", {}).get("qualType"),
                    children[0].get("type", {}).get("qualType"),
                )
                if conversion not in (
                    ("LValueToRValue", "unsigned int", "unsigned int"),
                    ("LValueToRValue", "unsigned int", "const unsigned int"),
                    ("IntegralCast", "unsigned int", "int"),
                    ("LValueToRValue", "RootRefine", "RootRefine"),
                    ("NullToPointer", "RootRefine", "std::nullptr_t"),
                ):
                    raise ValueError("unsupported XOR entry guard conversion")
            pending.append((children[0], False))
        elif kind == "DeclRefExpr":
            ref = _record(node.get("referencedDecl"))
            name = ref.get("name")
            if not isinstance(name, str) or (
                name != "max_band" and params.get(name) != ref.get("id")
            ):
                raise ValueError("XOR entry guard reference changed")
            if name == "max_band" and (
                ref.get("kind") != "VarDecl"
                or ref.get("type", {}).get("qualType") != "const unsigned int"
            ):
                raise ValueError("XOR entry bound reference changed")
            values.append(name)
        elif kind == "IntegerLiteral":
            value = node.get("value")
            if not isinstance(value, str) or not value.isdecimal():
                raise ValueError("invalid XOR entry guard literal")
            values.append(int(value))
        elif kind == "CXXNullPtrLiteralExpr":
            values.append(None)
        else:
            raise ValueError("unsupported XOR entry guard expression")
    if len(values) != 1:
        raise ValueError("invalid XOR entry guard term")
    return values[0]


def _entry_guard_expected(name: str) -> object:
    not_factor = ("&&", ("!=", "multiplier", 2), ("!=", "multiplier", 3))
    conditions: list[object] = [
        ("==", "numerator", 0),
        (">", "numerator", 65535 if name == "issue" else 255),
        ("<=", "denominator", 1) if name == "issue" else ("==", "denominator", 0),
        (">", "denominator", 255),
        ("==", ("%", "numerator", "denominator"), 0)
        if name == "issue"
        else (">", "whole", 15),
        ("==", "high", 0),
        (">", "high", "max_band" if name == "issue" else 20),
        ("==", "fractional", 0),
        (">", "fractional", "max_band"),
        ("==", "max_tail", 0),
        not_factor,
        ("&&", ("==", "multiplier", 3), ("==", ("%", "denominator", 3), 0))
        if name == "issue"
        else ("==", "refine", None),
    ]
    term = conditions[0]
    for condition in conditions[1:]:
        term = ("||", term, condition)
    return term


def _this_member(node: dict[str, Any], name: str) -> bool:
    node = _strip(node)
    children = ast_children(node)
    return (
        node.get("kind") == "MemberExpr"
        and node.get("name") == name
        and len(children) == 1
        and children[0].get("kind") == "CXXThisExpr"
    )


def _verify_set_whole(statements: list[dict[str, Any]]) -> None:
    """Check the actual base-eight extraction loop, without interpreting it."""
    whole = _declaration(statements[0], "whole")
    init = ast_children(whole)
    if len(init) != 1 or not _this_member(init[0], "whole_value_"):
        raise ValueError("XOR whole source changed")
    parts = ast_children(statements[1])
    if len(parts) != 2:
        raise ValueError("XOR whole loop changed")
    left, right = _binary(parts[0], "!=")
    if not _ref(left, "whole", str(whole["id"])) or not _literal(right, 0):
        raise ValueError("XOR whole loop guard changed")
    actions = _kind(parts[1], "CompoundStmt")
    if len(actions) != 2:
        raise ValueError("XOR whole loop actions changed")
    target, value = _binary(actions[0], "=")
    target = _strip(target)
    subscript = _kind(target, "CXXOperatorCallExpr")
    operator = subscript[0] if subscript else {}
    function = ast_children(operator)
    if (
        operator.get("kind") != "ImplicitCastExpr"
        or operator.get("castKind") != "FunctionToPointerDecay"
        or len(function) != 1
        or function[0].get("referencedDecl", {}).get("name") != "operator[]"
    ):
        raise ValueError("XOR whole subscript changed")
    if len(subscript) != 3 or not _this_member(subscript[1], "whole_"):
        raise ValueError("XOR whole output changed")
    index = subscript[2]
    index_children = ast_children(index)
    if (
        index.get("kind") != "ImplicitCastExpr"
        or index.get("castKind") != "IntegralCast"
        or index.get("type", {}).get("qualType") != "size_type"
        or len(index_children) != 1
    ):
        raise ValueError("XOR whole index conversion changed")
    inc = index_children[0]
    inc_children = ast_children(inc)
    if (
        inc.get("kind") != "UnaryOperator"
        or inc.get("opcode") != "++"
        or inc.get("isPostfix") is not True
        or len(inc_children) != 1
        or not _this_member(inc_children[0], "width_")
    ):
        raise ValueError("XOR whole width increment changed")
    casts = ast_children(value)
    if (
        value.get("kind") != "CXXStaticCastExpr"
        or value.get("castKind") != "NoOp"
        or value.get("type", {}).get("qualType") != "std::uint8_t"
        or len(casts) != 1
    ):
        raise ValueError("XOR whole digit cast changed")
    narrow = casts[0]
    narrow_children = ast_children(narrow)
    if (
        narrow.get("kind") != "ImplicitCastExpr"
        or narrow.get("castKind") != "IntegralCast"
        or narrow.get("type", {}).get("qualType") != "std::uint8_t"
        or len(narrow_children) != 1
    ):
        raise ValueError("XOR whole digit conversion changed")
    digit, radix = _binary(narrow_children[0], "%")
    if not _ref(digit, "whole", str(whole["id"])) or not _literal(radix, 8):
        raise ValueError("XOR whole digit changed")
    division = actions[1]
    args = ast_children(division)
    if (
        division.get("kind") != "CompoundAssignOperator"
        or division.get("opcode") != "/="
        or len(args) != 2
        or not _ref(args[0], "whole", str(whole["id"]))
        or not _literal(args[1], 8)
    ):
        raise ValueError("XOR whole division changed")


def _verify_entry_constructors(entry: dict[str, Any]) -> None:
    """Check constructor inputs and default width before the checked extraction loop."""
    for name, signature in (
        ("rational_ctor", "void (unsigned int, unsigned int, unsigned int)"),
        (
            "root_ctor",
            "void (unsigned int, unsigned int, unsigned int, unsigned int, RootRefine, void *)",
        ),
    ):
        node = _record(entry[name])
        if (
            node.get("kind") != "CXXConstructorDecl"
            or node.get("name") != "Source"
            or node.get("type", {}).get("qualType") != signature
        ):
            raise ValueError(f"XOR source constructor changed: {name}")
        children = ast_children(node)
        params = {
            str(x.get("name")): str(x.get("id"))
            for x in children
            if x.get("kind") == "ParmVarDecl"
        }
        initializers = [x for x in children if x.get("kind") == "CXXCtorInitializer"]

        def field(
            field_name: str, inits: list[dict[str, Any]] = initializers
        ) -> dict[str, Any]:
            matches = [
                x for x in inits if x.get("anyInit", {}).get("name") == field_name
            ]
            if len(matches) != 1:
                raise ValueError(f"XOR source initializer changed: {field_name}")
            init = matches[0]
            if (
                init.get("anyInit", {}).get("type", {}).get("qualType")
                != "unsigned int"
            ):
                raise ValueError(f"XOR source initializer type changed: {field_name}")
            values = ast_children(init)
            if len(values) != 1:
                raise ValueError(f"XOR source initializer changed: {field_name}")
            return values[0]

        whole = field("whole_value_")
        if name == "rational_ctor":
            numerator, denominator = _binary(whole, "/")
            if not (
                _ref(numerator, "numerator", params.get("numerator", ""))
                and _ref(denominator, "denominator", params.get("denominator", ""))
            ):
                raise ValueError("XOR rational whole initializer changed")
        elif not _ref(whole, "whole", params.get("whole", "")):
            raise ValueError("XOR root whole initializer changed")
        arrays = [
            x for x in initializers if x.get("anyInit", {}).get("name") == "whole_"
        ]
        if (
            len(arrays) != 1
            or arrays[0].get("anyInit", {}).get("type", {}).get("qualType")
            != "std::array<std::uint8_t, max_whole>"
        ):
            raise ValueError("XOR source whole capacity changed")
        width = field("width_")
        default = ast_children(width)
        if (
            width.get("kind") != "CXXDefaultInitExpr"
            or len(default) != 1
            or default[0].get("kind") != "InitListExpr"
            or ast_children(default[0])
        ):
            raise ValueError("XOR initial width changed")
        bodies = [x for x in children if x.get("kind") == "CompoundStmt"]
        if len(bodies) != 1:
            raise ValueError("XOR constructor body changed")
        actions = ast_children(bodies[0])
        if len(actions) != 1 or actions[0].get("kind") != "CXXMemberCallExpr":
            raise ValueError("XOR constructor set_whole call changed")
        call = ast_children(actions[0])
        if len(call) != 1 or not _this_member(call[0], "set_whole"):
            raise ValueError("XOR constructor set_whole call changed")
        check_no_macro(node)
    # These endpoints follow from the exact guards checked above: the rational
    # denominator is at least 2, while the root whole value is at most 15.
    if not (65535 // 2 < 8**5 and 15 < 8**5):
        raise ValueError("XOR whole capacity arithmetic changed")
