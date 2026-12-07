"""Source admission and refusal controls for numeric Q19 width work."""

from __future__ import annotations

from typing import Never

import pytest

from number_compiler.arithmetic.carry import native_reverse_actions
from number_compiler.resources.ledger import ResourceLedger


def test_native_width_source_stays_unopened_without_admission(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_NATIVE_REVERSE", "1")
    ledger = ResourceLedger(max_nodes=1)
    scratch = ledger.register("punctured-width-refusal", "temporary_work")

    def forbidden() -> Never:
        pytest.fail("bounded refusal opened the physical source")

    try:
        assert (
            native_reverse_actions.native_folded_width_action(
                ledger, scratch, 1, forbidden, 512
            )
            is None
        )
        assert ledger.nodes == ledger.entries == 0
    finally:
        ledger.mark_disposed(scratch)


def test_native_width_missing_extension_keeps_the_source_unopened(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_NATIVE_REVERSE", "1")
    monkeypatch.setattr(native_reverse_actions, "_load", lambda: None)
    ledger = ResourceLedger()
    scratch = ledger.register("punctured-width-missing", "temporary_work")

    def forbidden() -> Never:
        pytest.fail("missing native receiver opened the physical source")

    try:
        assert (
            native_reverse_actions.native_folded_width_action(
                ledger, scratch, 1, forbidden, 512
            )
            is None
        )
        assert ledger.nodes == ledger.entries == 0
    finally:
        ledger.mark_disposed(scratch)


def test_native_width_rejects_forged_output_and_releases_reservation(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    class Foreign:
        def add_folded_width(
            self, half: bytes, center: int, steps: int, cap: int
        ) -> tuple[bytes, int, int]:
            assert (half, center, steps, cap) == (b"", 1, 512, 300_000)
            return b"", 1, 511

    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_NATIVE_REVERSE", "1")
    monkeypatch.delenv("NUMBER_COMPILER_ENABLE_Q19_JOINT4", raising=False)
    monkeypatch.setattr(native_reverse_actions, "_load", lambda: Foreign())
    ledger = ResourceLedger()
    scratch = ledger.register("punctured-width-foreign", "temporary_work")
    try:
        with pytest.raises(RuntimeError, match="invalid native folded width receipt"):
            native_reverse_actions.native_folded_width_action(
                ledger, scratch, 1, lambda: (b"", 1), 512
            )
        assert ledger.nodes == ledger.entries == 0
    finally:
        ledger.mark_disposed(scratch)


def test_native_width_table_refusal_releases_reservation(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    class RefusingReceiver:
        def add_folded_joint4_width(
            self, half: bytes, center: int, steps: int, cap: int
        ) -> Never:
            assert (half, center, steps, cap) == (b"", 1, 512, 300_000)
            raise ValueError("causal quotient table budget exceeded")

    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_NATIVE_REVERSE", "1")
    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_Q19_JOINT4", "1")
    monkeypatch.setattr(native_reverse_actions, "_load", lambda: RefusingReceiver())
    ledger = ResourceLedger()
    scratch = ledger.register("punctured-width-table-refusal", "temporary_work")
    try:
        assert (
            native_reverse_actions.native_folded_width_action(
                ledger, scratch, 1, lambda: (b"", 1), 512
            )
            is None
        )
        assert ledger.nodes == ledger.entries == 0
    finally:
        ledger.mark_disposed(scratch)


def test_native_width_rejects_changed_source_before_kernel(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    class Receiver:
        def add_folded_width(
            self, half: bytes, center: int, steps: int, cap: int
        ) -> Never:
            pytest.fail("changed source reached the folded kernel")

    monkeypatch.setenv("NUMBER_COMPILER_ENABLE_NATIVE_REVERSE", "1")
    monkeypatch.delenv("NUMBER_COMPILER_ENABLE_Q19_JOINT4", raising=False)
    monkeypatch.setattr(native_reverse_actions, "_load", lambda: Receiver())
    ledger = ResourceLedger()
    scratch = ledger.register("punctured-width-changed-source", "temporary_work")
    try:
        with pytest.raises(ValueError, match="source width changed"):
            native_reverse_actions.native_folded_width_action(
                ledger, scratch, 3, lambda: (b"", 1), 512
            )
        assert ledger.nodes == ledger.entries == 0
    finally:
        ledger.mark_disposed(scratch)
