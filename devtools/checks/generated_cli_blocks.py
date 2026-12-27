"""Emit verified generated sections from a staged Git revision for docs review."""

import json
from pathlib import Path

from devtools.checks import cli_docs


def main() -> None:
    errors = cli_docs.check_cli_docs(Path.cwd())
    if errors:
        raise SystemExit("\n".join(errors))
    sections = (
        (cli_docs.START, cli_docs.capability_table, cli_docs.END),
        (cli_docs.OEIS_START, cli_docs.oeis_table, cli_docs.OEIS_END),
        (cli_docs.VIEWS_START, cli_docs.observation_view_table, cli_docs.VIEWS_END),
        (
            cli_docs.GROUPS_START,
            cli_docs.reflected_option_group_table,
            cli_docs.GROUPS_END,
        ),
    )
    print(
        json.dumps(["\n".join((start, table(), end)) for start, table, end in sections])
    )


if __name__ == "__main__":
    from devtools.runs import run_reported

    raise SystemExit(run_reported(main))
