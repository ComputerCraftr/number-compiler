"""The opt-in checker audits source records without granting runtime authority."""

from __future__ import annotations

import json
import sys
from importlib.util import find_spec
from pathlib import Path
from typing import Never

import pytest

from devtools.experiments.double_reverse import double_reverse_return_miter as miter
from devtools.experiments.double_reverse.double_reverse_collar_record import (
    admit_collar,
)
from number_compiler.api.cli import main as number_compiler
from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list,
    string_keyed_mapping,
)
from number_compiler.sequences.double_reverse.power import DoubleReverseTerm
from number_compiler.sequences.double_reverse.temporal_laurent_return import (
    source_laurent_accumulator_packet,
)
from number_compiler.sequences.double_reverse.temporal_residue_quotient import (
    CertifiedResidueTemporalAction,
)

pytestmark = pytest.mark.validation
_requires_z3 = pytest.mark.skipif(
    find_spec("z3") is None, reason="optional Z3 is absent"
)


def _packet(capsys: pytest.CaptureFixture[str]) -> dict[str, object]:
    raw: object = json.loads(capsys.readouterr().out)
    packet = string_keyed_mapping(raw)
    assert packet is not None
    return dict(packet)


def _cut_arguments(anchor: int = 16_384) -> list[str]:
    return ["cut415", "--seed", "1", "--anchor", str(anchor)]


def test_missing_backend_is_an_explicit_refusal_and_exact_cli_remains_available(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    looked_up: list[str] = []

    def missing(name: str) -> None:
        looked_up.append(name)
        raise ModuleNotFoundError(name)

    monkeypatch.setattr(miter, "import_module", missing)
    with pytest.raises(SystemExit) as helps:
        miter.main(["--help"])
    assert helps.value.code == 0
    assert "cut415" in capsys.readouterr().out
    assert looked_up == []
    assert miter.main(_cut_arguments()) == 2
    assert _packet(capsys) == {
        "status": "refused",
        "reason": "optional Z3 backend unavailable in this interpreter",
    }
    assert looked_up == ["z3"]
    previous = sys.modules.get("z3")
    assert number_compiler(["2rev10", "--seed", "1", "--nth", "4"]) == 0
    assert capsys.readouterr().out == "16\n"
    assert sys.modules.get("z3") is previous
    assert looked_up == ["z3"]


def test_bad_source_width_clock_and_unsupported_seed_refuse_before_solver(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str], tmp_path: Path
) -> None:
    def forbidden() -> None:
        pytest.fail("invalid source opened the solver")

    monkeypatch.setattr(miter, "_load_backend", forbidden)
    record = admit_collar(1, 16_384).record
    candidate = tmp_path / "record.json"
    for altered in (
        None,
        {**record, "width": record["width"] + 1},
        {**record, "lower_blocks": 144},
        {**record, "entry_support": []},
    ):
        candidate.write_text(json.dumps(altered), encoding="utf-8")
        assert miter.main([*_cut_arguments(), "--record", str(candidate)]) == 2
        assert _packet(capsys)["status"] == "refused"
    assert miter.main(_cut_arguments(8192)) == 2
    assert _packet(capsys)["status"] == "refused"
    assert miter.main(["projected", "--seed", "4"]) == 2
    assert _packet(capsys)["status"] == "refused"


def test_wrong_projected_phase_is_refused_before_solver(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    def mismatched(
        term: DoubleReverseTerm, prefix: int, action: CertifiedResidueTemporalAction
    ) -> dict[str, object]:
        return {
            **source_laurent_accumulator_packet(term, prefix, action),
            "anchor_phase": -1,
        }

    def forbidden() -> None:
        pytest.fail("unbound projected packet opened the solver")

    monkeypatch.setattr(miter, "source_laurent_accumulator_packet", mismatched)
    monkeypatch.setattr(miter, "_load_backend", forbidden)
    assert miter.main(["projected", "--seed", "168"]) == 2
    assert _packet(capsys)["status"] == "refused"


class _UndecidedSolver:
    def set(self, *, timeout: int) -> None:
        assert timeout > 0

    def from_string(self, formula: str) -> None:
        assert "(assert " in formula

    def check(self) -> str:
        return "unknown"

    def reason_unknown(self) -> str:
        return "timeout"

    def model(self) -> Never:
        pytest.fail("an unknown result has no usable model")


class _UndecidedBackend:
    Z3Exception: type[Exception] = RuntimeError

    def Solver(self) -> _UndecidedSolver:
        return _UndecidedSolver()

    def Int(self, name: str) -> object:
        return name


def test_timeout_unknown_does_not_fall_back_to_certificate(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(miter, "_load_backend", _UndecidedBackend)
    assert miter.main([*_cut_arguments(), "--timeout-ms", "1"]) == 2
    assert _packet(capsys) == {
        "status": "refused",
        "reason": "solver did not decide the audit: timeout",
    }


@pytest.mark.exhaustive
@pytest.mark.explicit_exhaustive
@_requires_z3
@pytest.mark.parametrize(("anchor", "first_mismatch"), ((16_384, 143), (24_576, 39)))
def test_real_collar_miter_and_synthetic_counterexample(
    anchor: int, first_mismatch: int, capsys: pytest.CaptureFixture[str]
) -> None:
    args = _cut_arguments(anchor)
    assert miter.main(args) == 0
    report = _packet(capsys)
    assert (report["status"], report["solver_result"]) == ("solver-checked", "unsat")
    assert report["independent_proof_verified"] is False
    assert report["lower_blocks"] == 216 and report["return_blocks"] == 432
    cases = report["divisor_witnesses"]
    assert is_object_list(cases)
    half = string_keyed_mapping(cases[-1])
    assert half is not None and half["lag"] == 216 and half["offset"] == first_mismatch
    assert miter.main([*args, "--poison-support"]) == 1
    negative = _packet(capsys)
    assert (negative["status"], negative["solver_result"]) == ("counterexample", "sat")
    witness = string_keyed_mapping(negative["witness"])
    assert witness is not None and witness["slot"] == 0
    record = admit_collar(1, anchor).record
    word = witness["word"]
    assert isinstance(word, str)
    assert word[1:] == record["two_return_image"][0][0][1:]
    assert word not in record["entry_support"][0]


@pytest.mark.exhaustive
@pytest.mark.explicit_exhaustive
@_requires_z3
@pytest.mark.parametrize(("seed", "period"), ((1, 90), (168, 30), (196, 90)))
def test_source_issued_projection_checks_astronomical_multiple_and_proper_divisors(
    seed: int, period: int, capsys: pytest.CaptureFixture[str]
) -> None:
    assert (
        miter.main(["projected", "--seed", str(seed), "--multiple", str(10**100)]) == 0
    )
    report = _packet(capsys)
    assert report["status"] == "solver-checked"
    assert report["primitive_macros"] == period
    assert report["physical_ticks_per_macro"] == 4
    assert report["independent_proof_verified"] is False
    cases = report["divisor_witnesses"]
    assert is_object_list(cases)
    witnesses = [string_keyed_mapping(case) for case in cases]
    assert {case["macros"] for case in witnesses if case} == {
        period // d for d in (2, 3, 5)
    }
    assert all(case and case["start"] != case["end"] for case in witnesses)
    if seed == 168:
        # An even residue outside this source's congruence guard is not licensed.
        assert report["guard_x_multiple"] == 6
        growth = report["first_mirrored_growth"]
        assert type(growth) is int
        x, a, b = 2, 0, 2
        alpha = 100 if growth else 82
        for _ in range(period):
            x, a, b = (
                160 * x % 198,
                (a + alpha * x + 99) % 198,
                (b + (159 - alpha) * x + 99) % 198,
            )
        assert (x, a, b) != (2, 0, 2)
