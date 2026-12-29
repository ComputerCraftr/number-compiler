"""Authenticate source constructors, request fields and entry guards in one Clang capture."""

from typing import Any

from devtools.verification.clang_carry_ast import ast_children, check_no_macro
from devtools.verification.clang_xor_seam import (
    ast_binary,
    ast_declaration,
    ast_kind,
    ast_literal,
    ast_member,
    ast_record,
    ast_ref,
    ast_returns_false,
    ast_strip,
)


def verify_xor_entry_capture(entry: dict[str, Any]) -> None:
    """Check declaration identities and constants, not execution semantics."""
    constants = {
        "max_band": 24,
        "max_whole": 5,
        "max_lower": 8,
        "octal_radix": 8,
        "max_rational_numerator": 65535,
        "max_small_radicand": 255,
        "max_root_whole": 15,
        "selected_word_digits": 20,
    }
    if set(entry) != {
        *constants,
        "issue",
        "issue_root",
        "set_whole",
        "rational_ctor",
        "root_ctor",
        "RationalInput",
        "RootInput",
        "SourceQuery",
        "issue_source",
    }:
        raise ValueError("XOR entry capture declarations changed")
    fields = verify_entry_records(entry)
    _verify_entry_constructors(entry, fields)
    for name, value in constants.items():
        node = ast_record(entry[name])
        children = ast_children(node)
        if not (
            node.get("kind") == "VarDecl"
            and node.get("name") == name
            and node.get("constexpr") is True
            and node.get("type", {}).get("qualType") == "const unsigned int"
            and len(children) == 1
            and (
                (
                    children[0].get("kind") == "IntegerLiteral"
                    and ast_literal(children[0], value)
                )
                or (
                    children[0].get("kind") == "ImplicitCastExpr"
                    and children[0].get("castKind") == "IntegralCast"
                    and children[0].get("type", {}).get("qualType")
                    == "const unsigned int"
                    and len(ast_children(children[0])) == 1
                    and ast_literal(ast_children(children[0])[0], value)
                )
            )
        ):
            raise ValueError(f"XOR entry constant changed: {name}")
        check_no_macro(node)
    signatures = {
        "issue": "bool (unsigned int, unsigned int, unsigned int, unsigned int, unsigned int, unsigned int, Proposal &)",
        "issue_root": "bool (unsigned int, unsigned int, unsigned int, unsigned int, unsigned int, unsigned int, unsigned int, RootRefine, void *, Proposal &)",
        "set_whole": "void ()",
    }
    for name, signature in signatures.items():
        node = ast_record(entry[name])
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
            _verify_set_whole(statements, str(entry["octal_radix"]["id"]))
            continue
        if [x.get("kind") for x in statements] != ["IfStmt", "DeclStmt", "ReturnStmt"]:
            raise ValueError(f"XOR entry body changed: {name}")
        guard = ast_children(statements[0])
        if len(guard) != 2 or not ast_returns_false(guard[1]):
            raise ValueError(f"XOR entry refusal changed: {name}")
        returned = ast_children(statements[2])
        if len(returned) != 1 or returned[0].get("kind") != "CallExpr":
            raise ValueError(f"XOR entry call changed: {name}")
        call = ast_children(returned[0])
        fn = call[0] if call else {}
        targets = ast_children(fn)
        target = targets[0] if len(targets) == 1 else {}
        if (
            len(call) != 4
            or fn.get("kind") != "ImplicitCastExpr"
            or fn.get("castKind") != "FunctionToPointerDecay"
            or target.get("kind") != "DeclRefExpr"
            or target.get("referencedDecl", {}).get("name") != "issue_source"
            or target.get("type", {}).get("qualType")
            != "bool (Source &, SourceQuery, Proposal &)"
            or target.get("referencedDecl", {}).get("id")
            != entry["issue_source"].get("id")
        ):
            raise ValueError(f"XOR entry call changed: {name}")
        params = {
            str(x.get("name")): str(x.get("id"))
            for x in ast_children(node)
            if x.get("kind") == "ParmVarDecl"
        }
        if _entry_guard_term(
            guard[0], params, {key: str(entry[key]["id"]) for key in constants}
        ) != entry_guard_expected(name):
            raise ValueError(f"XOR entry guard changed: {name}")
        source = ast_declaration(statements[1], "source")
        ids = {"source": str(source["id"]), **params}
        constructor = ast_children(source)
        expected_source: tuple[str, ...] = ("numerator", "denominator", "multiplier")
        input_type = "RationalInput"
        if name == "issue_root":
            expected_source += ("whole", "refine", "context")
            input_type = "RootInput"
        if (
            len(constructor) != 1
            or constructor[0].get("kind") != "CXXConstructExpr"
            or constructor[0].get("ctorType", {}).get("qualType")
            != f"void ({input_type})"
        ):
            raise ValueError(f"XOR entry source constructor changed: {name}")
        source_args = ast_children(constructor[0])
        if (
            len(source_args) != 1
            or source_args[0].get("kind") != "CXXFunctionalCastExpr"
            or source_args[0].get("type", {}).get("qualType") != input_type
        ):
            raise ValueError(f"XOR entry source constructor arguments changed: {name}")
        aggregate = ast_children(source_args[0])
        if (
            len(aggregate) != 1
            or aggregate[0].get("kind") != "InitListExpr"
            or aggregate[0].get("type", {}).get("qualType") != input_type
        ):
            raise ValueError(f"XOR entry source constructor arguments changed: {name}")
        source_args = ast_children(aggregate[0])
        if len(source_args) != len(expected_source):
            raise ValueError(f"XOR entry source constructor arguments changed: {name}")
        for argument, expected in zip(source_args, expected_source, strict=True):
            if expected not in ids or not ast_ref(argument, expected, ids[expected]):
                raise ValueError(f"XOR entry source input changed: {name}")
        if not ast_ref(call[1], "source", ids["source"]) or not ast_ref(
            call[3], "out", ids["out"]
        ):
            raise ValueError(f"XOR entry call argument changed: {name}")
        query = call[2]
        if (
            query.get("kind") != "InitListExpr"
            or query.get("type", {}).get("qualType") != "SourceQuery"
        ):
            raise ValueError(f"XOR entry call argument changed: {name}")
        args = ast_children(query)
        expected_query = ("high", "fractional", "max_tail", "multiplier")
        if len(args) != len(expected_query) or any(
            not ast_ref(arg, key, ids[key])
            for arg, key in zip(args, expected_query, strict=True)
        ):
            raise ValueError(f"XOR entry call argument changed: {name}")


def _entry_guard_term(
    root: dict[str, Any], params: dict[str, str], constants: dict[str, str]
) -> object:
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
            ref = ast_record(node.get("referencedDecl"))
            name = ref.get("name")
            if (
                not isinstance(name, str)
                or not isinstance(ref.get("id"), str)
                or (
                    constants.get(name) != ref.get("id")
                    and params.get(name) != ref.get("id")
                )
            ):
                raise ValueError("XOR entry guard reference changed")
            if name in constants and (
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


def _this_member(node: dict[str, Any], name: str) -> bool:
    node = ast_strip(node)
    children = ast_children(node)
    return (
        node.get("kind") == "MemberExpr"
        and node.get("name") == name
        and len(children) == 1
        and children[0].get("kind") == "CXXThisExpr"
    )


def _verify_set_whole(statements: list[dict[str, Any]], radix_id: str) -> None:
    """Check the actual base-eight extraction loop, without interpreting it."""
    whole = ast_declaration(statements[0], "whole")
    init = ast_children(whole)
    if len(init) != 1 or not _this_member(init[0], "whole_value_"):
        raise ValueError("XOR whole source changed")
    parts = ast_children(statements[1])
    if len(parts) != 2:
        raise ValueError("XOR whole loop changed")
    left, right = ast_binary(parts[0], "!=")
    if not ast_ref(left, "whole", str(whole["id"])) or not ast_literal(right, 0):
        raise ValueError("XOR whole loop guard changed")
    actions = ast_kind(parts[1], "CompoundStmt")
    if len(actions) != 2:
        raise ValueError("XOR whole loop actions changed")
    target, value = ast_binary(actions[0], "=")
    target = ast_strip(target)
    subscript = ast_kind(target, "CXXOperatorCallExpr")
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
    digit, radix = ast_binary(narrow_children[0], "%")
    if not ast_ref(digit, "whole", str(whole["id"])) or not ast_ref(
        radix, "octal_radix", radix_id
    ):
        raise ValueError("XOR whole digit changed")
    division = actions[1]
    args = ast_children(division)
    if (
        division.get("kind") != "CompoundAssignOperator"
        or division.get("opcode") != "/="
        or len(args) != 2
        or not ast_ref(args[0], "whole", str(whole["id"]))
        or not ast_ref(args[1], "octal_radix", radix_id)
    ):
        raise ValueError("XOR whole division changed")


def _typed_input_member(
    node: dict[str, Any], field: str, input_id: str, field_id: str
) -> bool:
    node = ast_strip(node)
    return node.get("referencedMemberDecl") == field_id and ast_member(
        node, field, "input", input_id
    )


def _verify_entry_constructors(
    entry: dict[str, Any], fields: dict[str, dict[str, str]]
) -> None:
    """Check constructor inputs and default width before the checked extraction loop."""
    for name, signature in (
        ("rational_ctor", "void (RationalInput)"),
        (
            "root_ctor",
            "void (RootInput)",
        ),
    ):
        node = ast_record(entry[name])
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
            field_name: str,
            inits: list[dict[str, Any]] = initializers,
            expected_type: str = "unsigned int",
        ) -> dict[str, Any]:
            matches = [
                x for x in inits if x.get("anyInit", {}).get("name") == field_name
            ]
            if len(matches) != 1:
                raise ValueError(f"XOR source initializer changed: {field_name}")
            init = matches[0]
            if init.get("anyInit", {}).get("type", {}).get("qualType") != expected_type:
                raise ValueError(f"XOR source initializer type changed: {field_name}")
            values = ast_children(init)
            if len(values) != 1:
                raise ValueError(f"XOR source initializer changed: {field_name}")
            return values[0]

        input_type = "RationalInput" if name == "rational_ctor" else "RootInput"
        for target, source_name in (
            ("denominator_", "denominator"),
            ("multiplier_", "multiplier"),
        ):
            if not _typed_input_member(
                field(target),
                source_name,
                params.get("input", ""),
                fields[input_type][source_name],
            ):
                raise ValueError(f"XOR source initializer input changed: {target}")
        if name == "rational_ctor":
            numerator, denominator = ast_binary(field("remainder_"), "%")
            if not (
                _typed_input_member(
                    numerator,
                    "numerator",
                    params.get("input", ""),
                    fields[input_type]["numerator"],
                )
                and _typed_input_member(
                    denominator,
                    "denominator",
                    params.get("input", ""),
                    fields[input_type]["denominator"],
                )
            ):
                raise ValueError("XOR source remainder changed")
        else:
            if not ast_literal(field("remainder_"), 0):
                raise ValueError("XOR root source remainder changed")
            for target, source_name, typ in (
                ("root_numerator_", "numerator", "unsigned int"),
                ("root_refine_", "refine", "RootRefine"),
                ("root_context_", "context", "void *"),
            ):
                if not _typed_input_member(
                    field(target, expected_type=typ),
                    source_name,
                    params.get("input", ""),
                    fields[input_type][source_name],
                ):
                    raise ValueError(
                        f"XOR root source initializer input changed: {target}"
                    )
        whole = field("whole_value_")
        if name == "rational_ctor":
            numerator, denominator = ast_binary(whole, "/")
            if not (
                _typed_input_member(
                    numerator,
                    "numerator",
                    params.get("input", ""),
                    fields["RationalInput"]["numerator"],
                )
                and _typed_input_member(
                    denominator,
                    "denominator",
                    params.get("input", ""),
                    fields["RationalInput"]["denominator"],
                )
            ):
                raise ValueError("XOR rational whole initializer changed")
        elif not _typed_input_member(
            whole, "whole", params.get("input", ""), fields["RootInput"]["whole"]
        ):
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


def verify_entry_records(entry: dict[str, Any]) -> dict[str, dict[str, str]]:
    """Check actual aggregate fields, declaration identities, types and order."""
    expected = {
        "RationalInput": (
            ("numerator", "unsigned int"),
            ("denominator", "unsigned int"),
            ("multiplier", "unsigned int"),
        ),
        "RootInput": (
            ("numerator", "unsigned int"),
            ("denominator", "unsigned int"),
            ("multiplier", "unsigned int"),
            ("whole", "unsigned int"),
            ("refine", "RootRefine"),
            ("context", "void *"),
        ),
        "SourceQuery": (
            ("high", "unsigned int"),
            ("fractional", "unsigned int"),
            ("max_tail", "unsigned int"),
            ("multiplier", "unsigned int"),
        ),
    }
    result: dict[str, dict[str, str]] = {}
    for name, wanted in expected.items():
        node = ast_record(entry[name])
        if (
            node.get("kind") != "CXXRecordDecl"
            or node.get("name") != name
            or node.get("completeDefinition") is not True
        ):
            raise ValueError(f"XOR aggregate declaration changed: {name}")
        fields = [
            item for item in ast_children(node) if item.get("kind") == "FieldDecl"
        ]
        if (
            tuple(
                (field.get("name"), field.get("type", {}).get("qualType"))
                for field in fields
            )
            != wanted
        ):
            raise ValueError(f"XOR aggregate fields changed: {name}")
        if any(not isinstance(field.get("id"), str) for field in fields):
            raise ValueError(f"XOR aggregate field identity missing: {name}")
        result[name] = {str(field["name"]): str(field["id"]) for field in fields}
        if len(set(result[name].values())) != len(fields):
            raise ValueError(f"XOR aggregate field identity repeated: {name}")
        check_no_macro(node)
    return result


def entry_guard_expected(name: str) -> object:
    not_factor = ("&&", ("!=", "multiplier", 2), ("!=", "multiplier", 3))
    conditions: list[object] = [
        ("==", "numerator", 0),
        (
            ">",
            "numerator",
            "max_rational_numerator" if name == "issue" else "max_small_radicand",
        ),
        ("<=", "denominator", 1) if name == "issue" else ("==", "denominator", 0),
        (">", "denominator", "max_small_radicand"),
        ("==", ("%", "numerator", "denominator"), 0)
        if name == "issue"
        else (">", "whole", "max_root_whole"),
        ("==", "high", 0),
        (">", "high", "max_band" if name == "issue" else "selected_word_digits"),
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
