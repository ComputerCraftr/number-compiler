import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from number_compiler.arithmetic.contracts.block_kernel import BaseBlockEffect
from tests.support.tile_kernel import make_tile_from_symbols, make_tile_runtime

_ledger, tiles, adapter, action, scheduler = make_tile_runtime(BaseBlockEffect(3))
source = make_tile_from_symbols(tiles, adapter, action, (0, 0, 0, 1))
application = scheduler.application(
    action,
    source.tile,
    adapter.initial_ports(action),
    adapter.wiring(action),
)
