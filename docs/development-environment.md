# Development environment and native execution

## Shared developer tooling

Initialize the [BSD tooling](https://github.com/ComputerCraftr/verified-tooling)
with `git submodule update --init --recursive` after cloning or updating.
CI uses `git clone --recurse-submodules` and checks
`git submodule status --recursive` for missing or mismatched revisions.
The gitlink at `verified_tooling` pins the exact revision. Run
`python -B -m unittest discover -s tests` from that directory for its
portable tests. Keep its license and origin notices with the source.

For offline use, initialize the submodule before disconnecting and keep its
Git objects available. Detached acceptance uses the local pinned revision.
The Linux guest receives a self-contained clone. Neither path fetches from
the network. Number Compiler owns the child watchdog, session registry and
proof gates. The shared process helpers supply Python flags and environment
defaults. The Pure lexer alone cannot certify imported theory syntax.

## Environment and native execution

Create and activate a virtual environment in `.venv`, then install the development tools
from [pyproject.toml](../pyproject.toml). For CPython 3.15 on macOS arm64:

```bash
python3.15 -m venv .venv
source .venv/bin/activate
python -m pip install -c devtools/typing/constraints-py315-macos.txt -e '.[dev,profile]'
npm ci --prefix devtools/typing --ignore-scripts
python -m pip check
```

Use the matching lock for your Python minor line and platform. On Linux
x86-64 with CPython 3.14 use the [x86-64 lock](../devtools/typing/constraints-py314-linux-x86_64.txt).

| CPython | macOS arm64 | Linux aarch64, including Colima |
| --- | --- | --- |
| 3.14 | [macOS lock](../devtools/typing/constraints-py314-macos.txt) | [Linux lock](../devtools/typing/constraints-py314-linux.txt) |
| 3.15 | [macOS lock](../devtools/typing/constraints-py315-macos.txt) | [Linux lock](../devtools/typing/constraints-py315-linux.txt) |

The quality runner requires exactly one lock for the CPython major and minor
version, operating system, and CPU architecture. The patch version in the
header records the interpreter used for the clean resolution. Each minor line
uses a separate environment and release validation run. Recreate `.venv` with
the selected interpreter when switching minor lines. For native checks, put
`clang-format` and `clang-tidy` on `PATH` and use a version of LLVM that supports
the checked-in configuration. Container runs need Git, `ps`, and an init
process that reaps orphaned children (`docker run --init`). Copy authored sources
and Git metadata onto the VM filesystem, use a Linux virtual environment, and run
the same `python -m devtools.checks.release --suite unit` command. Preserve its
evidence directory; do not substitute direct pytest or increase its deadlines.

For a bounded Colima validation turn, use `ColimaFence.prepare` and
`run_colima_turn` from `devtools.checks.colima_retirement`. The fence assigns
one container name, label and CID file, pins the Docker context and daemon,
and keeps the shared turn lease until that container is retired. A missing
CID, inaccessible daemon, or identity mismatch quarantines the lease for
inspection. Keep the CID directory until retirement is confirmed.

The constraints file includes transitive dependencies; it is generated from a
clean resolution of the declared extras. Other validation platforms need their
own clean resolution. The package still supports Python 3.11 and newer, checked
separately by installing the wheel with the minimum interpreter. The existing
installed-distribution checker accepts `--python-executable /path/to/python3.11`
for that smoke check; it remains subject to the normal command guard.

### Build native extensions

macOS ARM64 CPython wheel builds include the reversal, reflected C0,
continued-fraction, and periodic quotient tile extensions by default. Use a C++20 compiler and a fresh
build directory. On other targets these extensions are opt-in. To build a
pure-Python wheel, set `NUMBER_COMPILER_BUILD_NATIVE_REVERSE=0`,
`NUMBER_COMPILER_BUILD_REFLECTED_MULTIPLY=0`, and
`NUMBER_COMPILER_BUILD_CF_CONTINUANT=0`, and
`NUMBER_COMPILER_BUILD_NATIVE_POWER_QUOTIENT=0`, with the Collatz build flag unset.

```bash
NUMBER_COMPILER_BUILD_NATIVE_REVERSE=1 NUMBER_COMPILER_BUILD_CF_CONTINUANT=1 python -m pip wheel --no-deps .
```

`NUMBER_COMPILER_BUILD_COLLATZ_CARRY=1` adds the bounded scalar carry
kernel. An installed macOS ARM64 wheel uses it for eligible sparse
subgroups. Set `NUMBER_COMPILER_ENABLE_COLLATZ_CARRY=0` to select Python.

`NUMBER_COMPILER_BUILD_NATIVE_COMMA=1` adds the Comma decimal tile extension.
Set `NUMBER_COMPILER_ENABLE_NATIVE_COMMA=1` to exercise it in the installed
wheel. SIMD packing is selected at compile time for SSE2 or NEON. A portable
build retains the same cut and output guards.

### Select installed dispatch

After installing the wheel, workload-specific dispatch uses the eligible
native routes. A refused request uses the existing exact route within its
budget. These overrides exercise additional bounded routes for diagnosis.

`NUMBER_COMPILER_ENABLE_CF_SPATIAL_MACRO=1` enables ×5 spatial band
compilation and reuse for the ordered continued-fraction source. The
settled inlet must fit the requested rows and the query ledger. Once issued,
its packed successor can admit bands up to 64 columns. Band lookup uses
the ordered inlet and its incoming carries before opening any children.
With `NUMBER_COMPILER_ENABLE_CF_CONTINUANT=1`, misses can use the installed
C++ leaf to compute the output lanes and ordered row matrices together.
`NUMBER_COMPILER_ENABLE_COLLATZ_CARTIER=1`
enables the guarded affine first-hit solver for sparse centered carry cuts.
Both routes use the existing source admission and fall back when the
optional bounded route cannot be admitted. The source-issued weighted
Hermite query is available through `centered_carry_hermite`.

The registered ordered-matrix algebra checks composition. The
[centered carry theory](../proofs/isabelle/families/collatz/temporal_collatz/Collatz_Centered_Carry_Signal.thy)
checks the affine multiplier section for 3, 5, and 15 at precision at most
twice the stride exponent plus four. The first-hit solver and weighted Gram
contraction still need completeness proofs. The spatial macro remains
opt-in after matched admission-inclusive runs on Linux x86-64 showed slower
48-row source workloads.

See the [native route examples](development.md#native-route-examples).

### Reversal and spatial actions

On macOS ARM64, installed reversal wheels use the weighted Q19 projection
at the 512-tick checkpoint for admitted source widths. They also use the
5rev10 diagonal for admitted small-source actions from 1,024 through 4,096
ticks. `NUMBER_COMPILER_ENABLE_NATIVE_REVERSE=0` selects the portable
alternatives. `NUMBER_COMPILER_ENABLE_5REV10_NATIVE=0` disables only the
5rev10 dispatch. On Linux x86-64, installed reversal wheels also use the
guarded 5rev10 diagonal for nonzero sources up to 512 bits and 512 through
1,024 ticks. Linux ARM64 native wheels use the same 1,024–4,096-tick window
as macOS ARM64, with the 512-bit source limit. On Linux the extension is
available in wheels built with `NUMBER_COMPILER_BUILD_NATIVE_REVERSE=1`.

For an installed native reversal wheel, `NUMBER_COMPILER_ENABLE_REV10_DENSE=1`
selects the four-tick digitplane kernel on admitted reflected requests.
The existing family and resource checks apply before entry. Set
`NUMBER_COMPILER_DENSE_PORTABLE=1` to exercise the portable carry scan on
the same input. On ARM64 the kernel checks PMULL availability at runtime.

`NUMBER_COMPILER_ENABLE_REV10_FRONT=1` additionally enables the periodic
front inside that kernel. It checks the receiving carry planes and ordered
source digits before skipping work. From 2,048 ticks, a matched front
with at least 512 further source digits can also skip settled word updates
in that suffix. The native receipt counts the covered columns, word updates
skipped, and readiness lookups. The following command exercises the dense
×5 kernel on seed 73. The installed front tests also cover the physical
source motifs and refusal when the incoming carry planes differ.

See the [native route examples](development.md#native-route-examples).

On a native diagonal request, the kernel can recognize long periodic
interiors before opening the diagonal tables. It checks the actual digits,
their phase and the reach of both edges. This automatic path requires at
least 512 ticks, at least four source digits per tick and enough protected
columns to cover a third of the padded width. The remaining edges still use
the exact diagonal computation. Set `NUMBER_COMPILER_REV10_MACRO=0` to
disable the periodic shortcut for a matched comparison.

For sides 5–7, `NUMBER_COMPILER_ENABLE_REV10_SPATIAL=1` opts into sharing
rectangles across legal orientations. Each lookup checks both incoming
boundaries and transforms the outgoing boundaries back to the caller's
orientation. A full bank falls back to exact local work. This switch is
independent of the dense kernel.

For explicit native spatial-action trials, set
`NUMBER_COMPILER_REV10_MACRO=1` alongside the dense and family-native
overrides. The action bank keys each complete packed inlet and band before
opening child nodes. Set `NUMBER_COMPILER_REV10_CARTIER=1` as well to
try a source-checked closed Cartier action on periodic interiors. Unresolved
seams use the packed bank and refused graphs use the exact dense path.
The native ledger records action hits, leaf work, covered digits and port
construction. These flags remain opt-in.

The reflected 2rev10 source suffix uses the same issued-action lookup as
HashLife. After authenticating the source prefix, phase and remaining span,
it checks for a complete action before dispatching native work. A successful
native miss can publish under that same source-owned contract. The packed
bank still handles individual seam tiles inside one native call.

### Continued fractions and Antihydra

The reciprocal CF producer also works in pure Python.
`NUMBER_COMPILER_ENABLE_CF_PREPARED_PREFIX=1` enables exact rational
boundary pullback in the final CF block search after at least 256
coefficients have been committed. Short prefixes keep the existing comparison.

`NUMBER_COMPILER_ENABLE_ANTIHYDRA_LEAF=1` opts into the eight-return
carry fold in the same native wheel. The scratch owner keeps the 128-return
leaf limit and the existing safety minimum. Requests outside the native
precision or on a pure-Python wheel use the portable carry fold.

### Q19 carry and reflected boundaries

`NUMBER_COMPILER_ENABLE_Q19_ONE_BIRTH_INGRESS=1` enables the bounded
two-digit Q19 inlet check for source-transfer queries. The check requires
an authenticated first birth and agreement across the inlet alternatives.

`NUMBER_COMPILER_ENABLE_Q19_PHASE_DIAGONAL=1` lets the native
[palindrome search](../src/number_compiler/sequences/reverse_add/execution/q19_event_spans.py)
try a finite exclusion for decimal seeds starting with 9 and ending
with 8. For an even horizon from 4 through 1,024, it can rule out a hit
when the certified first and last digits differ at every positive step.
The [border guard](../src/number_compiler/sequences/reverse_add/admission/q19_phase_guard.py)
uses the original folded source. A matching pair, an uncertain carry,
a capped ledger or a missing kernel leaves the ordinary chronological
search in charge. This option does not certify further repetitions.

The reflected C0 extension can also be requested explicitly with
`NUMBER_COMPILER_BUILD_REFLECTED_MULTIPLY=1`.
On ARM64, the scheduler tries the installed C0 extension
at the original `2rev10` source for 512–8,192 physical ticks and positive
seeds of at most 16 bits. The issuer must reach a protected border within
16 ticks with an even remainder, admit the physical widths, and have an
uncapped ledger. From 4,096 ticks, the installed native reverse extension
can supply an eligible whole-source diagonal when the C0 route declines.
`NUMBER_COMPILER_ENABLE_REFLECTED_MULTIPLY=0` opts out of those root
paths. Setting it to `1` also allows the existing bounded dyadic C0 calls.

### Optional 2rev10 reflected cut

For repeated seed-1 reads at cut 415 on a retained compiler, set
`NUMBER_COMPILER_ENABLE_C0_CLIPPED_ATLAS=1` on a reflected native build.
The [clipped reader](../src/number_compiler/sequences/double_reverse/native_suffix_return.py)
uses a small rolling buffer to follow the two moving edges of the even
rail. It reads the current digits and their predecessor together. The
odd rail keeps its existing sweep. Only uncaptured reflected windows
ending at 416 and starting at 411, 412 or 413 qualify.

The scratch buffers run in sequence. Both checked inlets and the first
answer can still be live when the second answer is published. The
candidate reserves 29,824 source bits conservatively. The installed
comparison used `--max-state-bits 32768`. The default 4,096-bit request
keeps the existing path, as do pure wheels and requests with insufficient
workspace. The cell limit is unchanged.

### Optional 2rev10 return miter

From a checkout, use a Python interpreter with the optional `z3-solver`
package to run the developer audit. The ordinary CLI uses the existing exact
algebra and certificate paths.

```bash
PYTHONPATH=src python3 -m devtools.experiments.double_reverse.double_reverse_return_miter cut415 --seed 1 --anchor 16384
PYTHONPATH=src python3 -m devtools.experiments.double_reverse.double_reverse_return_miter projected --seed 168
```

`cut415` accepts the two reviewed seed-1 records at ticks 16,384 and 24,576.
It validates the recorded width, phase, three lower lanes, correlated
20-column collar, and selected digit-and-carry readouts. The records were
issued by composing the finite 216-block lower drive. The miter checks whether
a word of the recorded two-return image can escape the entry support. It
replays the maximal proper-divisor readout witnesses and does not acquire the
physical source or recompute its entire collar image. `--poison-support`
inserts a synthetic escaping word after admission to exercise the SAT path.

`projected` takes seeds 1, 168, and 196 through the source owner. It checks
the mod-198 accumulator at its admitted period and optional `--multiple`,
and replays counterexamples at the maximal proper divisors. Its four-tick
macro clock applies to the projected triple only.

A `solver-checked` result means Z3 found no mismatch for the admitted
encoding. The audit does not request or independently replay a solver proof
object. An independently replayed SAT witness exits 1. Invalid admission,
an unavailable solver, or a timeout or unknown result exits 2.

### Guarded edge checkpoints

On macOS ARM64, `NUMBER_COMPILER_ENABLE_REV10_TWO_ENDS=1` allows guarded
two-ended evaluation for the 2rev10 bank window and 5rev10 terminal source
transfer. The retained fringe carries exact physical width and both digit
orders. Advancement requires disjoint source coverage and a complete carry
halo.
`NUMBER_COMPILER_ENABLE_Q19_EDGE_CHECKPOINT=1` allows bounded reverse/add
boundary macros to reuse a source-qualified fringe when an inward non-EQ
reset fixes the high carry. Missing coverage or native support selects the
existing exact route. The certificates cover the selected edges, width, and
the halo required by each admitted advance.

### C++ formatting and compiler checks

Use four-space indentation for C++. On macOS, use Homebrew LLVM to check
formatting, C++20 compiler warnings, and clang-tidy under the command guard.

```bash
python -m devtools.checks.native_reverse_quality --llvm-bin "$(brew --prefix llvm)/bin"
```

On Linux, use `--linux-compiler g++` with Clang, clang-format and clang-tidy
also installed. The checker discovers tracked C++ translation units and
headers, compiles with each compiler's supported diagnostics, and runs
clang-tidy on each translation unit and each header in an owning compile
context. Missing tools and headers without an owner fail the check.
For a separate formatting and tracked-input coverage check, pass `--format-only`;
the full check still requires the compiler and clang-tidy passes.
Release quality runs the native compiler and lint plan in bounded stages and
requires complete, matching clean-source and tool evidence from every stage.
To run those stages independently, use `python -m devtools.checks.release --suite native-quality`.

Generate the editor compilation database for the active Python environment
with `python -m devtools.checks.native_reverse_quality --write-compilation-database`.
Regenerate it when the interpreter, checkout path or native sources change.
After installing the native wheel, run the guarded
[native reversal validation](../tests/validation/reversal/test_native_reverse.py) selection against it.
Native endpoint selection follows the proof and timing gates recorded in
the sprint.

### Run local checks

Use the environment's tools from the repository root:

```bash
ruff format .
python -m devtools.checks.release --suite quality
python -m devtools.checks.repository_policy
python -m devtools.checks.docs_index
python -m devtools.checks.isabelle_proof_index
python -m devtools.checks.release --suite unit
```

### Integration and release evidence

Ordinary main integration and release certification have separate receipts.
An `integration_scoped` record identifies a clean direct child of the reviewed
base. It cannot authorize a release. Use the full joined Python, proof and
Colima gates for a `release_certified` cut or nightly exhaustive validation.

### Isabelle formatting and mandatory lint

When a landing changes Isabelle sources, Stage 0 checks the changed files
against their exact base blobs. Run
`python -m devtools.checks.isabelle_format_ratchet --base HEAD` before committing.
Remove newly introduced trailing spaces and consecutive blank lines outside
protected tokens. Keep comments, strings, cartouches and embedded ML intact.
Use structured proofs and align apply scripts by open subgoals. Indentation
and isolated parentheses require contextual review.

Ordinary proof landings require the [Isabelle2026 linter](https://github.com/isabelle-prover/isabelle-linter/releases/tag/Isabelle2026-v1.0.0)
at commit `146d9fc0bbd304dd6f15fdb607331f7d81e92723`. Build its
`linter_base` component from that commit's GitHub source tarball in an
isolated Isabelle user home. Within the existing proof turn, after a
successful build, run this guarded command for each changed session owner.
Keep the same clean commit, warm heaps and stable checkout. Export a fresh
durable directory outside the checkout as `NUMBER_COMPILER_ISABELLE_LINT_RECEIPTS`
for both the issuer and the landing command.

```sh
python -m devtools.checks.isabelle_semantic_lint "$SESSION" \
  --isabelle "$ISABELLE" --receipt \
  --output "$NUMBER_COMPILER_ISABELLE_LINT_RECEIPTS/$SESSION"
```

The command checks the installed sources and the seven AFP mandatory rules,
requires fresh heaps and a PIDE report for every theory, and returns nonzero
for existing findings too. The landing command checks each report against
its recorded origin and refuses missing or changed evidence. The initial
`git diff --check origin/main` remains available before the proof build.
Upstream lint invokes the build manager internally. A rebuild invalidates
the report. Keep kernel, oracle and export checks in force.

### Proof identifier changes

For a proof identifier rename, run the affected registered Isabelle sessions
and check cache freshness. Keep the independent quality and repository policy
steps from the same revision. From the clean candidate, reconcile the local
runner outputs with the following command.

```sh
python -m devtools.checks.integration_scope --base "$BASE_SHA" \
  --policy "$POLICY_RUN" --proof "$PROOF_RUN" --fresh "$FRESHNESS_RUN"
```

Use durable directories from trusted local runners. The checker compares the
recorded steps and source identities and prints the input manifest digests.
It does not authenticate third-party files. For allowlisted prose-only edits
omit the proof and freshness directories. Catalog policy edits, executable
exports, changed session options, and mixed changes require separate review.

### Runtime validation and reuse

For runtime changes, check affected types, run the aggregate unit plan within
300 seconds including collection, and exercise the real installed native and
pure routes with targeted regressions. Rebuild native code for changed C++ or
build inputs. Check affected kernel sessions and exports. Shared infrastructure,
test harnesses, locks, or uncertain impact require the broader applicable gates.
The narrow checker refuses these paths.

The Python release lane stops at the first failed mandatory stage. Run
`python -m devtools.checks.release --suite python --acceptance --bounded-shards`
from a clean checkout. The 720-second pre-wheel clock starts before checkout,
includes scheduler waits and native quality, and ends before packaging.
The oracle and proof index runs first. Ruff, formatting, documentation,
dependencies and repository policy must pass before typing starts. Individual
quality commands retain their 60-second limits. Each Pyright batch uses the same command limit.
The source unit plan has one 300-second clock, including collection. A failed stage
cannot authorize wheel builds. The installed unit plan must cover the same
nodes plus all explicitly marked `requires_native` unit cases, followed by independently guarded validation and exhaustive shards.
Detached submission automatically looks for a prior original sealed Python run
in the same private receipt store. To force a fresh installed validation, add
`--no-reuse-python` to `python -m devtools.checks.release detached submit`.
Alternatively, pass `--reuse-python RUN_DIRECTORY` to select a source explicitly;
the opt-out and explicit selection cannot be combined. The ordinary Python
acceptance command uses explicit `--reuse-python` selection.

A candidate is only a hint. The verifier checks the original seal, committed
source, both wheels and installed environments, tools, policy, collection and
ordered shard plan. A source must be original: a run that already reused shards
cannot supply another reuse. The source trees must match, except that changes
limited to existing regular Markdown files under `docs/archive/` may be
accepted. Additions, deletions, renames and other source changes miss this
exception. The runner records the original commit and input digest for each
reused shard. Older runs without the required input records cannot supply
evidence. The aggregate unit gate still runs on the current checkout.

### Type checking and editor settings

Strict mypy and strict Pyright check `src`, `tests`, and `devtools`.
The quality runner invokes the repository-private Pyright installation in
serial, deterministic batches of at most 200 authored files, including
nonignored untracked sources. Each batch has the standard command guard and a
2-GiB Node heap; incomplete output or a failed batch fails the gate. Imported
modules remain analyzed. Put Node on PATH or set `NUMBER_COMPILER_NODE` to its
executable. No global or ephemeral `npx` installation is used. The quality preflight checks
every locked Python package and runs `pip check`. Acceptance installs the private
npm lock before analysis; put npm on PATH or set `NUMBER_COMPILER_NPM` to its
JavaScript CLI entrypoint. Shell wrappers are not used by the runner.

VS Code uses `.venv`, strict Pylance and open-file background diagnostics to
limit editor memory. The workspace recommends the Python, Pylance and Ruff
extensions; Ruff uses the selected environment so its version matches the
project's pinned development dependency. After creating `.venv` and installing
the project in editable mode, select `.venv/bin/python` with **Python: Select
Interpreter** if VS Code retained another interpreter from an earlier session.
The default interpreter setting applies when VS Code first chooses an
interpreter; it does not replace a previously selected one. The editable
installation makes source changes available immediately without reinstalling.
Pylance resolves the source tree through `src` and checks open files strictly.
The guarded sweep supplies whole-repository coverage. Evidence records the
Pylance extension version separately; a CLI Pyright pass does not certify
editor diagnostics. Ruff enables `E4`, `E7`, `E9`, `F`, `I`, `UP`, `B`, `ANN`,
`RUF100` and `TC004`, with preview disabled. `TC004` catches runtime references to
`TYPE_CHECKING` imports, including eager annotations on supported Python versions.
Maintained executable reproductions live under `devtools`; reviewed weekly records live under `docs/sprints`. New raw evidence goes to ignored `results/runs`; old local logs and scripts remain historical evidence, not maintained launchers. Repository-wide Ruff checks include every remaining authored Python file. There are no mypy error exclusions or inline mypy/Ruff suppressions
in the maintained roots.

Use the development dependency versions declared in `pyproject.toml`; validation
records the effective toolchain. The timeout plugin is explicitly pinned and
loaded by the shared runner. Runtime installation remains dependency-free and
supports Python 3.11 and newer.
