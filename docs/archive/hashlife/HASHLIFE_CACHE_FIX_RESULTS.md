> **Historical pre-bounded-cutover report.** The generic macro/residual counts below document earlier bugs and optimizations. Current production reverse/add/Collatz bypass that carrier; use `HASHLIFE_STATE_ACTION_GROWTH_RESULTS.md` and `HASHLIFE_METRICS_INTEGRITY_RESULTS.md` for current metrics.

# HashLife cache/canonicalization repair results — v0.59.9

> **Metrics-integrity correction:** the macro hit/miss figures in this historical
> pass remain valid, but its `retained_cache_entries` figures were an incomplete
> subtotal: they omitted leaf caches and persistent partition/symbolic algebra
> memos, and its tile-arena gauge was process-global rather than per-term. Use
> `HASHLIFE_METRICS_INTEGRITY_RESULTS.md` for current retained/cache/tile counts.

This pass is limited to the recursive quadtree/block runtime used by powered
reverse/add and physical Collatz. It removes the concrete late-hit,
noncanonical-ID, duplicate-state-space, cache-accounting, and avoidable
finite-carrier cutover defects. The remaining cold first-use scaling gate is
reported rather than hidden.

## Defects removed

- weak dyadic node lifetime combined with persistent integer-ID cache keys;
- noncanonical/recreated mirrored tile identity;
- duplicate source-index and composed-effect tile-action memos;
- a raw `SpacetimeBoundary` wrapper used as a second higher temporal carrier;
- functional/partition carrier overlap;
- higher-carrier selection controlled by `exponent <= 8` / `max_states=4096`;
- recursive state IDs depending on bulk-vs-leaf traversal segmentation;
- post-hoc partition behavioral aliases that changed child identity after parent
  recursive actions had retained the old child object;
- the now-unused cross-effect cache-compaction transaction that existed only to
  repair those late aliases;
- compiler/determinizer scalar probes retained as runtime cache entries;
- parent symbolic rows rebuilt through scalar Cartesian probing;
- repeated reconstruction of an immutable nested temporal effect key on every
  macro-cache lookup;
- Collatz T^8 falling into recursive history even though its T^4 child owns a
  complete exact 50/90-state boundary partition domain.

## Production state ownership now

Higher composed effects use one exact carrier at a time. A complete partition
carrier may be lifted one structural level only when the child proves that its
domain came from a complete extensional carrier. Physical Collatz consumes that
capability at T^8 and cuts over to recursive HashLife at T^16. Reverse/add does
not satisfy that small-domain condition and cuts over at T^8.

```text
_RecursiveBoundaryState
    = (canonical first-child anchor, canonical residual action root)

_RecursiveResidualAction
    = hash-consed dyadic action forest node
```

Incoming tiles are aligned to the residual scan origin before folding, so a
bulk dyadic tile and its recursively visited leaves converge to the same state
identity. Partition states have immutable/final IDs before a recursive parent can
retain them. Raw boundary-wrapper execution is absent from the production block
runtime.

## Final cold-cache measurements

The historical Collatz N=256 comparison reduced macro misses by 42.5% and
tile-output misses by 43.9%. The earlier retained-memory percentage used
incomplete accounting. The [action follow-up](HASHLIFE_ACTION_FIX_RESULTS.md)
and [metrics integrity audit](HASHLIFE_METRICS_INTEGRITY_RESULTS.md) retain
the corrected scope. Neither measurement closes cold first-use scaling.

## Verification

The focused HashLife, reverse/add and Collatz selection passed at this
checkpoint. It did not constitute a full repository release.
