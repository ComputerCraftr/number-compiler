# Architecture and ownership

## From source to result

A sequence query starts with a source, such as seed 120 for `2rev10`. Its
first step reverses the digits to 21 and doubles them to 42. A query follows
these ownership boundaries:

1. The **source** identifies the actual seed, coordinates and clock.
2. A **guard** checks the source, seams and resource bounds for an action.
3. A **canonical action** describes the admitted ordered transformation.
4. The **scheduler** composes or executes actions within their budgets.
5. A **readout** projects the requested value or digits.

A guard certifies only its stated source and demand. An action or a finite
prefix does not by itself authorize a later return or a broader scheduler route.
For concrete routes and open premises, see [from proof to production](proved-to-production.md)
and the family research links in the [documentation index](index.md).

### Ordered reversal actions

For radix `b`, multiplier `2 ≤ m < b`, digit `d` and inlet `0 ≤ c < m`,
`divmod(m*d+c, b)` yields the next carry and the emitted digit. Composition
preserves both, in traversal order. The divisor-only H kernel needs its own
guard. A closed border can authorize a border read only within the proved
width, trimming and source conditions. Interior reads need their own proof.

## Package responsibilities

The supported entry points live in `number_compiler.api`. Package-level exports
are intentional API declarations, not compatibility dispatchers.

| Package | Responsibility |
| --- | --- |
| `arithmetic` | Carry monoids, finite functions, formulas, polynomial/field arithmetic, immutable contracts |
| `hashlife.actions` | Temporal construction and algebra |
| `hashlife.tiles` | Exact canonical content, completed results, bindings and leases |
| `hashlife.interfaces` and `hashlife.behavior` | Certified transfer and observation semantics |
| `hashlife.execution` | Iterative dependency execution |
| `hashlife.observation` | Point and extent observation |
| `sequences` | Family recurrences, source admission and adapters, including reverse/add, `2rev10`, `5rev10`, Collatz, Antihydra, primes and Fermat/Mersenne |
| `projection` | Radix conversion, explicit output and capped microblocks |
| `resources` | Budgets, ownership and measured execution accounting |

Fermat and Mersenne share the concrete `sequences.power_numbers` algebra rather
than duplicating it into two implementations. Their public specifications and
compiled terms remain separate.

Public reverse/add, physical Collatz, and supported generic compositions use
the [tile scheduler](../src/number_compiler/hashlife/execution/tile_scheduler.py).
Temporal composition shares canonical tiles, completed
midpoints, and results with admitted observations. Family adapters establish
the exact source, applicable action, and scope of that reuse. See
[release status](release-status.md) for the remaining construction and
performance obligations.

## Query reuse

Each `NumberCompiler` instance can retain up to eight recent powered term
owners by default. Repeated requests and compatible Collatz radix views can
reuse those owners. Set `max_cached_terms=0` to disable this per-instance
cache. DAG memory and shared process caches have separate accounting. Each
standalone CLI invocation starts a new process. [Metrics reference](metrics.md)

## Development and ownership checks

Developer checks, independent proof construction, benchmarks and experiments
live in regular `devtools` packages outside the production distribution.
Immutable kernel loading and validation remain in arithmetic contracts where
public execution requires them. Explicitly requested output construction lives
in projection; it does not authorize eager intermediate construction in points.

Package boundaries are checked from imports and the actual file tree. Generated
build inventories and historical migration lists are not sources of truth.

The [scheduler optimization guide](hashlife-optimization.md) records remaining
execution and measurement gates. The [reverse/add research synthesis](research/reverse-add.md)
maps the local carry/output and radial research to these owners without reviving
the old image/provider runtime.

The [carry-domain quotient notes](architecture/carry-domain-quotients.md) document
the reverse/add transport and birth collision witnesses, Collatz two-wire carry
law, projected frame characters, and the distinction between those research
results and validated production reuse.
