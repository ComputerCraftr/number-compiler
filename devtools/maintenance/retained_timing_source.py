"""Recognize references to retained timing inputs of a failed run."""

import json
from pathlib import Path

from number_compiler.arithmetic.contracts.input_validation import (
    is_object_list_instance,
    string_keyed_mapping,
)


def retained_timing_reference(
    path: Path, content: bytes, run: Path, root: Path, commit: object
) -> bool:
    """Match only a release timing argument and its exact source records."""

    def valid_sources(timing_sources: object) -> bool:
        if (
            not is_object_list_instance(timing_sources)
            or type(timing_sources) is not list
        ):
            return False
        matches = [
            row
            for item in timing_sources
            if (row := string_keyed_mapping(item)) is not None
            and row.get("path") == str(run)
        ]
        if len(matches) != 1 or set(matches[0]) != {"path", "commit", "nodes"}:
            return False
        nodes = matches[0].get("nodes")
        if (
            commit is None
            or matches[0].get("commit") != commit
            or type(nodes) is not int
            or nodes <= 0
        ):
            return False
        return True

    mentions = content.count(run.name.encode())
    if mentions != 1 and not (path.name == "manifest.json" and mentions == 2):
        return False
    try:
        schedule_value: object = json.loads(content)
    except ValueError:
        return False
    schedule = string_keyed_mapping(schedule_value)
    if type(schedule_value) is not dict or schedule is None:
        return False
    if path.name in {"schedule.json", "summary.json"}:
        return valid_sources(schedule.get("timing_sources"))
    elif path.name == "all-request.json":
        selectors = schedule.get("selectors")
        if (
            set(schedule)
            != {"suite", "selectors", "mark", "workers", "timings", "scratch"}
            or schedule.get("suite") != "all"
            or schedule.get("timings") != [str(run)]
            or type(schedule.get("workers")) is not int
            or type(schedule.get("mark")) is not str
            or type(schedule.get("scratch")) is not str
            or not is_object_list_instance(selectors)
            or not all(type(item) is str for item in selectors)
        ):
            return False
    elif path.name == "manifest.json":
        command = schedule.get("command")
        if (
            schedule.get("cwd") != str(root)
            or not is_object_list_instance(command)
            or type(command) is not list
            or not all(type(item) is str for item in command)
            or command[1:3] != ["-m", "devtools.checks.release"]
            or command.count("--timings") != 1
        ):
            return False
        index = command.index("--timings")
        if index + 1 >= len(command) or command[index + 1] not in (
            str(run),
            str(run.relative_to(root)),
        ):
            return False
        if mentions == 2:
            steps = schedule.get("steps")
            if not is_object_list_instance(steps) or type(steps) is not list:
                return False
            evidence = [
                row
                for item in steps
                if (row := string_keyed_mapping(item)) is not None
                and row.get("name") == "all-evidence"
            ]
            if len(evidence) != 1:
                return False
            detail = string_keyed_mapping(evidence[0].get("detail"))
            return detail is not None and valid_sources(detail.get("timing_sources"))
    else:
        return False
    return True
