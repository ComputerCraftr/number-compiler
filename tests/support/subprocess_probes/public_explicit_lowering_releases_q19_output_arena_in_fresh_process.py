import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
import gc

from number_compiler import ReverseAddPoweredTerm
from number_compiler.arithmetic.fields.dyadic_tile import tile_arena_metrics
from number_compiler.sequences.reverse_add.admission.source_images import (
    ReverseImagePayload,
)

assert tile_arena_metrics()["canonical_nodes"] == 0
term = ReverseAddPoweredTerm(196, 16)
output = term.digits()
assert output
workspace = term.published_workspace
assert workspace is not None
owner = workspace.adapter.audit_snapshot().q19_owner
assert owner is not None
image = workspace.audit_snapshot().image
assert image is not None
payload = workspace.scheduler.source_image_core().view(image).payload
assert isinstance(payload, ReverseImagePayload)
assert payload.pair_output is not None
owner.validate(payload.pair_output)
assert payload.pair_output.output_width == len(output)
assert any(
    item.role == "reverse_pair_output_grammar" and item.entries > 0
    for item in term.resource_ledger.inventory()
)
assert tile_arena_metrics()["canonical_nodes"] == 0
workspace.dispose()
assert term.resource_ledger.entries == term.resource_ledger.nodes == 0
del output, owner, workspace, term
gc.collect()
assert tile_arena_metrics()["canonical_nodes"] == 0
