# Seed-1 complementary graph evidence

At cuts 109, 760 and 5631 the observed cut output alternates when the
full left interface follows the seed-1 trace and the right inlet is free.
The recurrent graph has many hidden histories. The one-bit selector
predicts this output under that boundary contract.

| Seed-1 cut | Width | Selector offset | Macro states | Ordered pairs |
|---|---:|---:|---:|---:|
| 109 | 14 | +7 | 9 | 36 |
| 760 | 18 | +9 | 11 | 56 |
| 5631 | 20 | +12 | 12 | 64 |

The retained archive receipts report one recurrent SCC. They report
852 states at 109/14, 1967 at 760/18 and 4542 at 5631/22, with two
free-right edges per state. A narrower aperture permits same-sheet
returns. The 5631 seed-1 graph is distinct from the seed-196 cut-5631
rail in the adjacent certificate.

Run `PYTHONPATH=src python proofs/certificates/seed1_complementary/graphs/check.py /tmp`
from the repository root. This verifies both supplied archive hashes,
source-strip hashes, the absorption receipt and agreement with the
production carry stencil on all 1,000 neighborhoods. It does not regenerate
the graph tiers. Add `--full` to run both original graph reconstruction
suites in scratch, including the one-bit selector and narrow controls.
The source strips are hash checked here, while their binding to the full
seed orbit requires the archive's separate literal source replay.

The graph assertions are executable evidence. They are conditional on the
fixed full left interface and do not establish arbitrary global extension
or an Isabelle or LRAT theorem. The checker retains no generated graph.
