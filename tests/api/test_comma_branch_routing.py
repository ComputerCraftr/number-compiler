"""Public names preserve comma coordinates and source admission boundaries."""

import json

import pytest

from number_compiler.api.cli import main
from number_compiler.api.cli_requests import parse_request


def test_comma_alias_preserves_legacy_value_and_packet(
    capsys: pytest.CaptureFixture[str],
) -> None:
    results: list[dict[str, object]] = []
    for name in ("comma", "a367620", "A367620"):
        assert (
            main(
                [
                    name,
                    "--nth",
                    "1",
                    "--info",
                    "safety.certificate",
                    "--format",
                    "json",
                ],
                shared_cache=False,
            )
            == 0
        )
        results.append(json.loads(capsys.readouterr().out))
    assert [row["family"] for row in results] == ["comma", "a367620", "a367620"]
    assert all(
        row["value"] == "20" and row["index_unit"] == "oeis_index" for row in results
    )
    assert results[1] == results[2]
    assert results[0]["info"] == results[1]["info"]


def test_branch_no_value_reports_fork_coordinate_without_admitting(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm

    def forbidden(*args: object, **kwargs: object) -> None:
        raise AssertionError("undemanded branch was evaluated")

    monkeypatch.setattr(RankFreeCommaTerm, "branch", forbidden)
    assert (
        main(
            [
                "comma-branches",
                "--nth",
                "315",
                "--no-value",
                "--info",
                "metrics",
                "--format",
                "json",
            ],
            shared_cache=False,
        )
        == 0
    )
    result = json.loads(capsys.readouterr().out)
    assert (
        result["family"],
        result["index"],
        result["index_unit"],
        result["value"],
    ) == ("comma-branches", 315, "comma_fork_index", None)
    assert result["info"]["metrics"]["execution_metrics_scope"] == "not_requested"
    assert "execution_metrics" not in result["info"]["metrics"]


@pytest.mark.parametrize("name", ("comma-branches", "A400003", "a400003"))
@pytest.mark.parametrize("bad_index", ("0", "-1"))
def test_branch_rejects_nonpositive_indices(name: str, bad_index: str) -> None:
    with pytest.raises(ValueError, match="index must be at least 1"):
        parse_request([name, "--nth", bad_index])


@pytest.mark.parametrize("name", ("comma-branches", "A400003"))
def test_branch_rejects_invalid_budgets_and_foreign_source(name: str) -> None:
    with pytest.raises(ValueError):
        parse_request([name, "--nth", "1", "--max-comma-work", "0"])
    with pytest.raises(SystemExit):
        parse_request([name, "--nth", "1", "--seed", "21"])


def test_comma_names_appear_in_help_and_listing(
    capsys: pytest.CaptureFixture[str],
) -> None:
    assert main(["--list-families"]) == 0
    listing = capsys.readouterr().out
    assert "comma: --nth" in listing
    assert "A400003 (comma-branches)" in listing
    with pytest.raises(SystemExit) as error:
        parse_request(["comma-branches", "--help"])
    assert error.value.code == 0
    assert "source-20 safe path" in capsys.readouterr().out


def test_branch_owner_refusal_is_reported_without_a_value(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm

    def rejected(self: RankFreeCommaTerm, index: int) -> int:
        assert index == 314
        raise PermissionError("injected rejected source lease")

    monkeypatch.setattr(RankFreeCommaTerm, "branch", rejected)
    assert main(["A400003", "--nth", "314", "--format", "json"]) == 2
    output = capsys.readouterr()
    assert output.out == ""
    assert "injected rejected source lease" in output.err


@pytest.mark.parametrize("name", ("comma-branches", "A400003", "a400003"))
def test_branch_first_fork_uses_indexed_source(
    name: str, capsys: pytest.CaptureFixture[str]
) -> None:
    assert (
        main(
            [name, "--nth", "1", "--info", "metrics", "--format", "json"],
            shared_cache=False,
        )
        == 0
    )
    result = json.loads(capsys.readouterr().out)
    assert result["value"] == "0"
    assert result["index"] == 1 and result["index_unit"] == "comma_fork_index"
    work = result["info"]["metrics"]["execution_metrics"]["comma"]
    assert work["index_cycle_decodes"] == 1
    assert work["index_round_decodes"] == 0
    assert "writer_completions" not in work


def test_unavailable_branch_certificate_reports_failure(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    from number_compiler.sequences.comma.rankfree_query_owner import RankFreeCommaTerm

    def unavailable(_owner: RankFreeCommaTerm) -> dict[str, object]:
        return {"status": "unknown", "reason": "source proof unavailable"}

    monkeypatch.setattr(RankFreeCommaTerm, "certificate_status", unavailable)
    assert (
        main(
            [
                "A400003",
                "--nth",
                "8",
                "--no-value",
                "--info",
                "safety.certificate",
                "--format",
                "json",
            ]
        )
        == 3
    )
    output = json.loads(capsys.readouterr().out)
    assert output["value"] is None
    certificate = output["info"]["safety.certificate"]
    assert certificate["status"] == "unknown"
    assert certificate["index"] == 8 and certificate["index_unit"] == "comma_fork_index"
