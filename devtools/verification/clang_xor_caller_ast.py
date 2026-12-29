"""Check the typed selected XOR geometry and delegation, not Python admission."""

from typing import Any, cast

from devtools.verification.clang_carry_ast import ast_children, check_no_macro
from devtools.verification.clang_xor_word_ast import elaborate_octal_one_row

_U = "unsigned int"
_W = "std::uint64_t"
_G = "Geometry"


def _pattern(
    kind: str, typ: str = "", tag: str = "", *children: object
) -> tuple[object, ...]:
    return kind, typ, tag, children


def _ref(name: str, typ: str) -> object:
    return _pattern("DeclRefExpr", typ, name)


def _load(name: str, typ: str, result: str | None = None) -> object:
    return _pattern(
        "ImplicitCastExpr", result or typ, "LValueToRValue", _ref(name, typ)
    )


def _int(value: int, result: str = _U) -> object:
    return _pattern(
        "ImplicitCastExpr",
        result,
        "IntegralCast",
        _pattern("IntegerLiteral", "int", str(value)),
    )


def _constant(name: str) -> object:
    return _pattern(
        "ImplicitCastExpr",
        _U,
        "IntegralCast",
        _pattern("ImplicitCastExpr", "int", "LValueToRValue", _ref(name, "const int")),
    )


def _binary(op: str, typ: str, left: object, right: object) -> object:
    return _pattern("BinaryOperator", typ, op, left, right)


def _throw(message: str) -> object:
    return _pattern(
        "CompoundStmt",
        "",
        "",
        _pattern(
            "ExprWithCleanups",
            "void",
            "",
            _pattern(
                "CXXThrowExpr",
                "void",
                "",
                _pattern(
                    "CXXFunctionalCastExpr",
                    "std::invalid_argument",
                    "ConstructorConversion",
                    _pattern(
                        "CXXBindTemporaryExpr",
                        "std::invalid_argument",
                        "",
                        _pattern(
                            "CXXConstructExpr",
                            "std::invalid_argument",
                            "",
                            _pattern(
                                "ImplicitCastExpr",
                                "const char *",
                                "ArrayToPointerDecay",
                                _pattern(
                                    "StringLiteral",
                                    f"const char[{len(message) + 1}]",
                                    f'"{message}"',
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        ),
    )


def _call(name: str, signature: str, result: str, *args: object) -> object:
    return _pattern(
        "CallExpr",
        result,
        "",
        _pattern(
            "ImplicitCastExpr",
            signature.replace(" (", " (*)(", 1),
            "FunctionToPointerDecay",
            _ref(name, signature),
        ),
        *args,
    )


def _compare(
    tree: dict[str, Any], pattern: object, declarations: dict[str, str]
) -> None:
    pending: list[tuple[dict[str, Any], object]] = [(tree, pattern)]
    while pending:
        node, raw_expected = pending.pop()
        if not isinstance(raw_expected, tuple):
            raise ValueError("invalid XOR caller contract")
        expected = cast(tuple[object, ...], raw_expected)
        if len(expected) != 4:
            raise ValueError("invalid XOR caller contract")
        kind, typ, tag, child_value = expected
        if not isinstance(child_value, tuple):
            raise ValueError("invalid XOR caller child contract")
        expected_children = cast(tuple[object, ...], child_value)
        type_obj = node.get("type", {})
        if not isinstance(type_obj, dict):
            raise ValueError("missing XOR caller type")
        actual_type = cast(dict[str, Any], type_obj).get("qualType", "")
        actual_tag = (
            node.get("name")
            or node.get("opcode")
            or node.get("value")
            or node.get("castKind")
            or ""
        )
        if node.get("kind") == "DeclRefExpr":
            ref = node.get("referencedDecl", {})
            if not isinstance(ref, dict):
                raise ValueError("invalid XOR caller reference")
            ref_fields = cast(dict[str, object], ref)
            actual_tag = ref_fields.get("name", "")
            if not isinstance(actual_tag, str) or declarations.get(
                actual_tag
            ) != ref_fields.get("id"):
                raise ValueError("XOR caller declaration target changed")
        if node.get("kind") == "MemberExpr":
            member = node.get("name")
            if (
                not isinstance(member, str)
                or node.get("isArrow") is not False
                or declarations.get("field:" + member)
                != node.get("referencedMemberDecl")
            ):
                raise ValueError("XOR geometry field target changed")
        children = ast_children(node)
        if (node.get("kind"), actual_type, actual_tag) != (kind, typ, tag) or len(
            children
        ) != len(expected_children):
            raise ValueError("XOR caller typed AST differs from contract")
        pending.extend(zip(children, expected_children, strict=True))


def verify_xor_caller_ast(namespace: dict[str, Any], row: dict[str, Any]) -> None:
    """Validate geometry and selected in the same translation unit as one_row."""
    if (
        namespace.get("kind") != "NamespaceDecl"
        or namespace.get("name") != "octal_word"
    ):
        raise ValueError("invalid XOR caller namespace")
    geometries = [
        node
        for node in ast_children(namespace)
        if node.get("kind") == "CXXRecordDecl"
        and node.get("name") == "Geometry"
        and node.get("completeDefinition") is True
    ]
    if len(geometries) != 1:
        raise ValueError("missing XOR geometry record")
    geometry = geometries[0]
    raw_definition: object = geometry.get("definitionData")
    if not isinstance(raw_definition, dict):
        raise ValueError("missing XOR geometry layout")
    definition = cast(dict[str, Any], raw_definition)
    if not all(
        definition.get(key) is True
        for key in ("isAggregate", "isTrivial", "isStandardLayout")
    ):
        raise ValueError("nontrivial XOR geometry record")
    fields = [
        node for node in ast_children(geometry) if node.get("kind") == "FieldDecl"
    ]
    if [
        (field.get("name"), field.get("type", {}).get("qualType")) for field in fields
    ] != [("bits", _U), ("mask", _W)]:
        raise ValueError("unexpected XOR geometry fields")
    if any(
        node.get("kind") not in ("FieldDecl", "CXXRecordDecl")
        and node.get("isImplicit") is not True
        for node in ast_children(geometry)
    ):
        raise ValueError("unexpected XOR geometry member")
    requests = [
        node
        for node in ast_children(namespace)
        if node.get("kind") == "CXXRecordDecl"
        and node.get("name") == "GeometryRequest"
        and node.get("completeDefinition") is True
    ]
    if len(requests) != 1:
        raise ValueError("missing XOR geometry request record")
    request = requests[0]
    request_data: object = request.get("definitionData")
    if not isinstance(request_data, dict) or not all(
        cast(dict[str, Any], request_data).get(key) is True
        for key in ("isAggregate", "isTrivial", "isStandardLayout")
    ):
        raise ValueError("nontrivial XOR geometry request")
    request_fields = [
        node for node in ast_children(request) if node.get("kind") == "FieldDecl"
    ]
    if [
        (field.get("name"), field.get("type", {}).get("qualType"))
        for field in request_fields
    ] != [("occupied", _W), ("width", _U), ("mode", _U)] or any(
        not isinstance(field.get("id"), str) for field in request_fields
    ):
        raise ValueError("unexpected XOR geometry request fields")
    if any(
        node.get("kind") not in ("FieldDecl", "CXXRecordDecl")
        and node.get("isImplicit") is not True
        for node in ast_children(request)
    ):
        raise ValueError("unexpected XOR geometry request member")
    functions = [
        node for node in ast_children(namespace) if node.get("kind") == "FunctionDecl"
    ]
    by_name: dict[str, dict[str, Any]] = {}
    for node in functions:
        name = node.get("name")
        if name in ("geometry", "selected", "one_row"):
            if name in by_name:
                raise ValueError("ambiguous XOR caller declaration")
            by_name[name] = node
    if set(by_name) != {"geometry", "selected", "one_row"}:
        raise ValueError("missing XOR caller declaration")
    if elaborate_octal_one_row(by_name["one_row"]) != elaborate_octal_one_row(row):
        raise ValueError("XOR caller row differs from imported row")
    declarations = {name: node["id"] for name, node in by_name.items()}
    declarations.update(
        {"field:" + field["name"]: field["id"] for field in request_fields}
    )
    for name, value in (("max_word_digits", "20"), ("paired_mode", "93")):
        constants = [
            node
            for node in ast_children(namespace)
            if node.get("kind") == "VarDecl" and node.get("name") == name
        ]
        if len(constants) != 1:
            raise ValueError("missing XOR geometry constant")
        constant = constants[0]
        check_no_macro(constant)
        children = ast_children(constant)
        constant_type: object = constant.get("type")
        if (
            constant.get("constexpr") is not True
            or not isinstance(constant_type, dict)
            or cast(dict[str, object], constant_type).get("qualType") != "const int"
            or len(children) != 1
            or children[0].get("kind") != "IntegerLiteral"
            or children[0].get("value") != value
            or children[0].get("type", {}).get("qualType") != "int"
            or ast_children(children[0])
            or not isinstance(constant.get("id"), str)
        ):
            raise ValueError("invalid XOR geometry constant")
        declarations[name] = constant["id"]
    for name in ("geometry", "selected"):
        fn = by_name[name]
        check_no_macro(fn)
        local = dict(declarations)
        pending = [fn]
        while pending:
            node = pending.pop()
            if node.get("kind") in ("ParmVarDecl", "VarDecl"):
                ident = node.get("id")
                decl_name = node.get("name")
                if (
                    not isinstance(ident, str)
                    or not isinstance(decl_name, str)
                    or decl_name in local
                ):
                    raise ValueError("ambiguous XOR caller local")
                local[decl_name] = ident
            pending.extend(ast_children(node))
        _compare(fn, _geometry() if name == "geometry" else _selected(), local)


def _geometry() -> object:
    width = _load("width", "const unsigned int", _U)
    mode = _load("mode", "const unsigned int", _U)
    occupied = _load("occupied", "const std::uint64_t", _W)
    rejected_mode = _pattern(
        "ParenExpr",
        "bool",
        "",
        _binary(
            "&&",
            "bool",
            _binary(
                "&&",
                "bool",
                _binary("!=", "bool", mode, _int(2)),
                _binary("!=", "bool", mode, _int(3)),
            ),
            _binary("!=", "bool", mode, _constant("paired_mode")),
        ),
    )
    bad_geometry = _binary(
        "||",
        "bool",
        _binary(
            "||",
            "bool",
            _binary("<", "bool", width, _int(1)),
            _binary(">", "bool", width, _constant("max_word_digits")),
        ),
        rejected_mode,
    )
    bits = _pattern(
        "VarDecl", "const unsigned int", "bits", _binary("*", _U, _int(3), width)
    )
    one = _pattern(
        "CXXFunctionalCastExpr",
        _W,
        "NoOp",
        _pattern("InitListExpr", _W, "", _int(1, _W)),
    )
    mask = _pattern(
        "VarDecl",
        "const std::uint64_t",
        "mask",
        _binary(
            "-",
            _W,
            _pattern(
                "ParenExpr",
                _W,
                "",
                _binary("<<", _W, one, _load("bits", "const unsigned int", _U)),
            ),
            _int(1, _W),
        ),
    )
    outside = _binary(
        "!=",
        "bool",
        _pattern(
            "ParenExpr",
            _W,
            "",
            _binary(
                "&",
                _W,
                occupied,
                _pattern(
                    "UnaryOperator", _W, "~", _load("mask", "const std::uint64_t", _W)
                ),
            ),
        ),
        _int(0, _W),
    )
    request = _pattern("ParmVarDecl", "GeometryRequest", "request")
    request_values = tuple(
        _pattern(
            "DeclStmt",
            "",
            "",
            _pattern(
                "VarDecl",
                "const " + typ,
                name,
                _pattern(
                    "ImplicitCastExpr",
                    typ,
                    "LValueToRValue",
                    _pattern(
                        "MemberExpr", typ, name, _ref("request", "GeometryRequest")
                    ),
                ),
            ),
        )
        for name, typ in (("occupied", _W), ("width", _U), ("mode", _U))
    )
    return _pattern(
        "FunctionDecl",
        "Geometry (GeometryRequest)",
        "geometry",
        request,
        _pattern(
            "CompoundStmt",
            "",
            "",
            *request_values,
            _pattern(
                "IfStmt",
                "",
                "",
                bad_geometry,
                _throw("invalid octal word action geometry"),
            ),
            _pattern("DeclStmt", "", "", bits),
            _pattern("DeclStmt", "", "", mask),
            _pattern(
                "IfStmt", "", "", outside, _throw("octal word outside admitted extent")
            ),
            _pattern(
                "ReturnStmt",
                "",
                "",
                _pattern(
                    "InitListExpr",
                    _G,
                    "",
                    _load("bits", "const unsigned int", _U),
                    _load("mask", "const std::uint64_t", _W),
                ),
            ),
        ),
    )


def _selected() -> object:
    src, ref, width, mode, inlet = (
        _load("source", _W),
        _load("reflected", _W),
        _load("width", _U),
        _load("mode", _U),
        _load("inlet", _U),
    )
    geom = "Geometry (GeometryRequest)"
    row = "Row (std::uint64_t, Geometry, std::uint64_t, unsigned int, unsigned int)"
    params = tuple(
        _pattern("ParmVarDecl", typ, name)
        for name, typ in (
            ("source", _W),
            ("reflected", _W),
            ("width", _U),
            ("mode", _U),
            ("inlet", _U),
        )
    )
    bounds = _pattern(
        "VarDecl",
        "const Geometry",
        "bounds",
        _pattern(
            "ImplicitCastExpr",
            "const Geometry",
            "NoOp",
            _call(
                "geometry",
                geom,
                _G,
                _pattern(
                    "InitListExpr",
                    "GeometryRequest",
                    "",
                    _binary("|", _W, src, ref),
                    width,
                    mode,
                ),
            ),
        ),
    )
    reject = _binary(
        "||",
        "bool",
        _binary("==", "bool", mode, _constant("paired_mode")),
        _binary(">=", "bool", inlet, mode),
    )
    call = _call(
        "one_row",
        row,
        "Row",
        src,
        _pattern("CXXConstructExpr", _G, "", _ref("bounds", "const Geometry")),
        ref,
        mode,
        inlet,
    )
    return _pattern(
        "FunctionDecl",
        "Row (std::uint64_t, std::uint64_t, unsigned int, unsigned int, unsigned int)",
        "selected",
        *params,
        _pattern(
            "CompoundStmt",
            "",
            "",
            _pattern("DeclStmt", "", "", bounds),
            _pattern(
                "IfStmt", "", "", reject, _throw("invalid selected octal carry inlet")
            ),
            _pattern("ReturnStmt", "", "", call),
        ),
    )


def _guard_expression(root: dict[str, Any]) -> str:
    """Translate the already shape-checked unsigned guard expression."""
    operators = {
        "||": "\\<or>",
        "&&": "\\<and>",
        "==": "=",
        "!=": "\\<noteq>",
        "<": "<",
        ">": ">",
        ">=": "\\<ge>",
        "*": "*",
        "-": "-",
        "|": "OR",
        "&": "AND",
    }
    values: list[str] = []
    pending: list[tuple[dict[str, Any], bool]] = [(root, False)]
    while pending:
        node, finished = pending.pop()
        kind = node.get("kind")
        children = ast_children(node)
        if finished:
            if kind == "UnaryOperator":
                value = values.pop()
                values.append(f"((2^64 - 1) XOR {value})")
            elif kind == "BinaryOperator":
                right = values.pop()
                left = values.pop()
                opcode = node.get("opcode")
                if opcode == "<<":
                    values.append(f"({left} * 2^{right})")
                elif isinstance(opcode, str) and opcode in operators:
                    values.append(f"({left} {operators[opcode]} {right})")
                else:
                    raise ValueError("unsupported XOR caller operator")
            else:
                raise ValueError("unsupported XOR caller expression")
        elif kind in (
            "ParenExpr",
            "ImplicitCastExpr",
            "CXXFunctionalCastExpr",
            "InitListExpr",
        ):
            if len(children) != 1:
                raise ValueError("invalid XOR caller expression wrapper")
            pending.append((children[0], False))
        elif kind == "IntegerLiteral":
            literal_value: object = node.get("value")
            if (
                not isinstance(literal_value, str)
                or not literal_value.isdecimal()
                or children
            ):
                raise ValueError("invalid XOR caller literal")
            values.append(literal_value)
        elif kind == "DeclRefExpr":
            ref: object = node.get("referencedDecl")
            if not isinstance(ref, dict):
                raise ValueError("invalid XOR caller reference")
            name: object = cast(dict[str, object], ref).get("name")
            if (
                not isinstance(name, str)
                or name
                not in (
                    "source",
                    "reflected",
                    "occupied",
                    "width",
                    "mode",
                    "inlet",
                    "bits",
                    "mask",
                    "max_word_digits",
                    "paired_mode",
                )
                or children
            ):
                raise ValueError("unknown XOR caller variable")
            values.append(
                {
                    "occupied": "(source OR reflected)",
                    "max_word_digits": "20",
                    "paired_mode": "93",
                }.get(name, name)
            )
        elif kind in ("BinaryOperator", "UnaryOperator"):
            if len(children) != (2 if kind == "BinaryOperator" else 1):
                raise ValueError("invalid XOR caller operator arity")
            if kind == "UnaryOperator" and node.get("opcode") != "~":
                raise ValueError("unsupported XOR caller unary operator")
            pending.append((node, True))
            pending.extend((child, False) for child in reversed(children))
        else:
            raise ValueError("unsupported XOR caller expression node")
    if len(values) != 1:
        raise ValueError("invalid XOR caller expression stack")
    return values[0]


def elaborate_xor_caller_guards(
    namespace: dict[str, Any], row: dict[str, Any]
) -> tuple[str, str, str, str, str]:
    """Return AST-derived bits, mask, two geometry failures and selected failure."""
    verify_xor_caller_ast(namespace, row)
    functions = {
        node.get("name"): node
        for node in ast_children(namespace)
        if node.get("kind") == "FunctionDecl"
        and node.get("name") in ("geometry", "selected")
    }
    geometry = ast_children(ast_children(functions["geometry"])[-1])
    selected = ast_children(ast_children(functions["selected"])[-1])
    bits = ast_children(ast_children(geometry[4])[0])[0]
    mask = ast_children(ast_children(geometry[5])[0])[0]
    expressions = (
        bits,
        mask,
        ast_children(geometry[3])[0],
        ast_children(geometry[6])[0],
        ast_children(selected[1])[0],
    )
    return cast(
        tuple[str, str, str, str, str],
        tuple(_guard_expression(expr) for expr in expressions),
    )
