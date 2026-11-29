"""Shared test code must not share warmed execution state or import test cases."""

import ast
from pathlib import Path

from number_compiler.arithmetic.contracts.block_kernel import BaseBlockEffect
from tests.support.diamond_query import build as build_application
from tests.support.diamond_runtime import build as build_runtime


def test_diamond_test_helpers_do_not_depend_on_collected_test_modules() -> None:
    contracts = Path(__file__).resolve().parent
    tests = contracts.parent.parent

    def is_test_module(name: str) -> bool:
        parts = name.split(".")
        return parts[0] == "tests" and any(
            part.startswith("test_") for part in parts[1:]
        )

    for path in (
        *contracts.glob("test_diamond*.py"),
        *tests.joinpath("support").glob("*.py"),
    ):
        tree = ast.parse(path.read_text())
        for node in ast.walk(tree):
            if isinstance(node, ast.ImportFrom):
                module = node.module or ""
                assert not is_test_module(module) and all(
                    not is_test_module(f"{module}.{alias.name}") for alias in node.names
                ), (
                    path,
                    node.lineno,
                )
            elif isinstance(node, ast.Import):
                assert all(not is_test_module(alias.name) for alias in node.names), (
                    path,
                    node.lineno,
                )


def test_shared_runtime_factory_always_creates_a_fresh_execution_scope() -> None:
    effect = BaseBlockEffect(2)
    first, first_root = build_runtime(effect, (1, 2, 1), 4, 1)
    second, second_root = build_runtime(effect, (1, 2, 1), 4, 1)
    assert first.ledger is not second.ledger
    assert first_root.owner is not second_root.owner
    before = second.ledger.snapshot()
    first.point(first_root, 0)
    assert second.ledger.snapshot() == before


def test_shared_application_factory_always_creates_a_fresh_execution_scope() -> None:
    effect = BaseBlockEffect(2)
    first = build_application(effect, (1, 2, 1), 4, 1)
    second = build_application(effect, (1, 2, 1), 4, 1)
    assert first.ledger is not second.ledger
    assert first.root.owner is not second.root.owner
    before = second.ledger.snapshot()
    first.point(0)
    assert second.ledger.snapshot() == before
