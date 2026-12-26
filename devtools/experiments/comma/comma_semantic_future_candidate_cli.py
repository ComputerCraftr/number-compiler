"""Stage an untrusted source-derived ordered live graph."""

import argparse
import json
from pathlib import Path

from devtools.experiments.comma.comma_live_graph_export import stage_live_graph_bytes
from devtools.experiments.comma.comma_semantic_future_candidate import (
    chart_live_graph_record,
    write_new,
)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    record = chart_live_graph_record()
    payload = stage_live_graph_bytes(record, charge_work=lambda _amount: None)
    write_new(args.output, payload.decode("ascii"))
    print(json.dumps({"output": str(args.output), "authority": record["authority"]}))
