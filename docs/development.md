# Development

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

```bash
NUMBER_COMPILER_ENABLE_NATIVE_REVERSE=1 number-compiler 5rev10 --seed 73 --nth 1024
NUMBER_COMPILER_ENABLE_CF_RECIPROCAL=1 NUMBER_COMPILER_ENABLE_CF_CONTINUANT=1 number-compiler antihydra --nth 0 --no-value --info arithmetic.continued-fraction --safety-horizon 4096
```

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

```bash
NUMBER_COMPILER_ENABLE_NATIVE_REVERSE=1 NUMBER_COMPILER_ENABLE_REV10_DENSE=1 \
  number-compiler 5rev10 --seed 73 --nth 1024 --format json
```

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

The reciprocal CF producer also works in pure Python.
`NUMBER_COMPILER_ENABLE_CF_PREPARED_PREFIX=1` enables exact rational
boundary pullback in the final CF block search after at least 256
coefficients have been committed. Short prefixes keep the existing comparison.

`NUMBER_COMPILER_ENABLE_ANTIHYDRA_LEAF=1` opts into the eight-return
carry fold in the same native wheel. The scratch owner keeps the 128-return
leaf limit and the existing safety minimum. Requests outside the native
precision or on a pure-Python wheel use the portable carry fold.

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

Use the environment's tools from the repository root:

```bash
ruff format .
python -m devtools.checks.release --suite quality
python -m devtools.checks.repository_policy
python -m devtools.checks.docs_index
python -m devtools.checks.isabelle_proof_index
python -m devtools.checks.release --suite unit
```

Ordinary main integration and release certification have separate receipts.
An `integration_scoped` record identifies a clean direct child of the reviewed
base. It cannot authorize a release. Use the full joined Python, proof and
Colima gates for a `release_certified` cut or nightly exhaustive validation.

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

## Commit subjects

Follow [Conventional Commits 1.0.0](https://www.conventionalcommits.org/en/v1.0.0/)
for new commits. Write `<type>(<scope>): <description>` and omit the
parentheses when no scope applies. Use a lowercase type and a short imperative
description. Put the family or subsystem in the optional scope. For example,
use `perf(rev10): reuse reflected boundary actions` or
`test(cf): check ordered products across a carry seam`.

| Type | Use |
| --- | --- |
| `feat` | Add a supported capability |
| `fix` | Repair incorrect behavior |
| `perf` | Improve measured performance |
| `refactor` | Reorganize code while preserving behavior |
| `test` | Add or correct verification |
| `docs` | Update documentation |
| `build` | Change packaging or native builds |
| `ci` | Change automated validation |
| `chore` | Maintain repository tooling or metadata |

Install the two local Git hooks once per clone from the checkout root.
Linked worktrees share that installation. Rerun the installer to upgrade
the previous reviewed version. It refuses a custom hooks directory, symlink
or unknown hook. Review conflicts before replacing any hook. The scripts
require Python 3.11 or newer and Git.

```sh
python3 devtools/maintenance/commit_policy.py install
python3 devtools/maintenance/check_commit_policy.py
```

The message hook checks the first line of each new commit against the types
above. Reviewers check the imperative wording. The push hook checks every
commit newly introduced to `refs/heads/main`, including commits made with
`git commit --no-verify`. It rejects merges, deletion, creation and
non-fast-forward updates of main. Development branches retain their existing
push policy. These local checks can be bypassed by disabling Git hooks.

Before freezing a candidate, compare the topic with current `origin/main`
using `git cherry` and review replays with `git range-diff`. Fold repair
iterations into their logical unpublished change and give independent changes
distinct subjects. Both pre-push and the landing command reject adjacent
byte-identical subjects, including a repeat of the remote tip. Earlier
history and nonadjacent matches are outside that check. Amendments may retain
their subject. Keep published main intact.

Every main landing must start with the tracked command below, even in a
fresh clone without hooks. Choose `docs`, `proof`, `runtime`, `tooling` or
`release`. Run from the clean candidate with full commit IDs and pass the
required gate command and its arguments after `--`. The preflight checks
for scoped landings that the exact clean candidate is a named local branch in
a registered, persistent worktree outside temporary and archive storage. The
complete release scope also accepts a clean detached checkout. It checks
the reviewed base against live `origin/main` and verifies each incoming
subject and parent before starting the command. For a release of the
already published tip the incoming range is empty.

```sh
python3 -m devtools.checks.release landing "$SCOPE" "$BASE_SHA" "$CANDIDATE_SHA" -- "$@"
```

This preflight does not grant acceptance. Verify the relevant receipts and
repeat the range check before the fast-forward. Stop on any change to the
remote base or candidate. Only push the verified tip without force.

```sh
python3 devtools/maintenance/commit_policy.py check "$BASE_SHA" "$CANDIDATE_SHA"
```

Separate an optional body from the subject with a blank line. Explain why
the change is needed and how it was verified. Separate optional footers
from the preceding text with a blank line. Mark any incompatible change
with `!` immediately before the colon or a `BREAKING CHANGE:` footer.
Describe the incompatibility in the subject if the footer is omitted.
For example, a hypothetical API migration could read

```text
feat(api)!: require an explicit radix for digit bands

Previously the reader assumed decimal for every family.

BREAKING CHANGE: Pass the source radix when requesting a band.
```

## Executable source policy

The policy owner is [`repository_policy.py`](../devtools/checks/repository_policy.py),
with regression gates in [`test_repository_policy.py`](../tests/repository/test_repository_policy.py)
and [`test_python_clones.py`](../tests/repository/test_python_clones.py). Run
`python -m devtools.checks.repository_policy` for machine-readable violations;
`python -m devtools.checks.release --suite unit --select tests/repository/test_repository_policy.py --select tests/repository/test_python_clones.py`
checks both the implementation and the actual repository. The quality release
suite runs the same owner and fails on any violation.

- Python implementations/stubs, Isabelle theories/ML and ROOT/ROOTS sources have
  a 1,000-physical-line cap. Generated results and external environments remain
  outside authored source; tests and developer tools are included. Names such as
  `build`, `dist` and `venv` inside authored packages do not exempt those modules.
- The static call graph rejects resolved direct/mutual recursion, including
  local/module/captured callable aliases, async functions, methods and lambdas.
  Comprehension, exception, match and enclosing scopes remain distinct. Calls in
  nested definition defaults/decorators belong to their executing outer function.
  Conditional aliases conservatively retain both branches; sequential assignment
  analysis is not flow-sensitive. This is not a proof about arbitrary dynamic
  dispatch, deep attribute chains, `super()` or generated Python.
- [`python_clones.py`](../devtools/checks/python_clones.py) rejects substantial
  alpha-equivalent bodies and statement blocks: at least 24 expression/statement
  nodes and either three executable statements or one statement containing at
  least three arithmetic, Boolean, comparison, conditional or comprehension
  operations. Large literal tables and thin forwarding calls alone do not qualify.
  It checks complete suites and contiguous three-statement windows, including
  distinct same-line fragments and substantial lambda bodies. Bound local names
  and captured closure bindings are
  normalized; argument positions, binding relationships, literals, operators,
  external names and attribute names remain significant. Comments and docstrings
  cannot conceal copies. Hash matches require exact canonical-token equality.

This is a structural clone policy, not an arbitrary algorithm-equivalence prover.
There is no duplicate-code baseline, path allowlist or suppression mechanism.
Independent oracle implementations must not be casually replaced by production
calls merely to clear a finding; preserve independent coverage when resolving
the reported duplication. The JSON report includes each location and the exact
thresholds. Existing violations keep the command and repository test red.

## Unit and exhaustive validation suites

Repository pytest execution must use the shared runner. Direct invocations fail
before collection with the equivalent guarded command. The unit selection excludes
`validation` and `exhaustive` cases. `exhaustive` runs the marked finite sweeps in
a guarded worker plan. `all` includes validation and exhaustive cases except
explicit-only extended sweeps, alongside the other release gates. The extended
block-power multibase, 64-tick memo and 256-tick blank-tail sweeps, the 255-tick
lazy reverse retention check, width 7–8 factored-carrier and threshold-geometry
sweeps, the extended Collatz occurrence and harmonic response sweeps, the large
F4 complete-unit control, the full special-number successor carrier audits,
the complete Comma B1 chart and B32 power sweeps, the Comma all-phase
Entry/Near and 91-entry root audits, the full Comma finite mask comparison,
the extended projection and decimal cylinder audits, and extra reflected
boundary seeds remain available through `exhaustive`.
The deep pure-wheel Rev10 C0 and parent-relative acquisitions also remain
available there. Set `NUMBER_COMPILER_INSTALLED_PURE_PYTHON` to the interpreter
with the pure wheel installed when selecting those cases. Bounded pure-wheel
checks still exercise the same guarded actions in the normal Python release.
The `all` and `python` suites run each selected release
node exactly once and reject `--select`. Repeated `--select` arguments narrow unit and exhaustive runs or
select cases from the canonical P0 files. An explicit unit selection can
include validation and exhaustive cases. An explicit exhaustive selection
keeps the exhaustive filter.

```bash
python -m devtools.checks.release --suite unit
python -m devtools.checks.release --suite exhaustive
python -m devtools.checks.release --suite all --acceptance
python -m devtools.checks.release --suite unit --workers 2 --select tests/arithmetic
python -m devtools.checks.release --suite unit --select tests/repository/test_process_guard.py
python -m devtools.checks.release --suite serial-baseline
```

Run standalone research probes through the same process guard from the locked
environment. A directly launched interpreter runs outside its process tree.
Use a fresh directory for the command log and footprint report.

```bash
evidence=$(mktemp -d)
python -m devtools.checks.process_guard --output "$evidence/probe.log" \
  --report "$evidence/probe.json" -- python /path/to/probe.py
```

Add `--unit-only` to a selected unit run to exclude validation and exhaustive cases,
matching the default unit suite's marker filter. Use this without `--profile`
when measuring whether a subset fits the unit timing budget.

To locate expensive functions in a failing performance selection, add `--profile`.
The runner writes `unit.pstats` (or `p0.pstats`) beside the phase timing log. Read
it with Python's `pstats` module. Profiling includes collection and fixture work,
retains the same execution limits, and is development-only; its overhead must not
be confused with an unprofiled acceptance measurement.

The validation directory contains independent proofs and research experiments.
Long integration workloads and complete repository AST/Isabelle dependency scans
beside their subsystem tests carry the `validation` marker. Small correctness,
ownership, budget, identity, poison-route and checker-fixture regressions remain
in the unit suite. Classification changes selection, not test assertions,
fixtures, parameter values, watchdogs or runtime budgets. New long workloads must
declare their validation role. A failing unit test is not moved merely to hide it.
Tests that require a native extension or a specific operating system run in release
validation. Portable refusal and
fallback cases remain in unit coverage.

The `all`, `python` and `exhaustive` suites use a worker plan by default,
including a targeted exhaustive selection. The plan can run up to twelve pytest workers
concurrently. The launcher caps concurrency by available CPU and memory,
using 512 MiB of planning headroom for the controller and 288 MiB per worker.
These are scheduling allowances. The outer guard measures the complete Python
process tree against one 4 GiB cap, including collection, workers, their
descendants and the ordered serial subset. Each test keeps its 60-second
watchdog. Workers use private scratch directories outside the checkout.
Their cache, log, active-test, timing and JUnit paths stay with the run evidence.
Test files stay together except for audited exhaustive modules
whose parameter cases construct independent contexts. The scheduler balances
estimated setup, call, and teardown time using phase records from recent guarded
runs. Full Python release runs prefer previous release plans with a complete
collection. Use `--timings PATH` to supply a specific run directory. A prior run can
contribute complete timings even if it was interrupted. The current collection
determines which tests run. Timing and resource probes and explicitly marked
`serial` files run without overlapping workers.
Mark a test `serial` when it needs an uncontended host or shared ordering.

Read-only dependency, Ruff, documentation and proof-index checks also overlap
during `all` and `python` under one 60-second command envelope. Standalone `quality` overlaps
those checks only when `--workers` is supplied. Release tests reuse the passing
proof-index summary from the same guarded quality run. A standalone test run
builds its own index when required. Toolchain installation, typing,
repository-policy publication, packaging and proof builds keep their ordered
stages. Use `--workers N` with `unit`, `p0`, `exhaustive`, `quality`, `python` or `all`
to bound their respective worker plans. Without `--workers`, `unit` and `p0`
use one pytest process. `--suite serial-baseline` provides a complete unfiltered
single-process check under the suite deadline. Its evidence is separate from
release acceptance. Live Linux subreaper cases are collected on Linux.
Darwin kernel peer tests are selected only on macOS before partitioning.
The simulated procfs and live process snapshot controls run on both hosts.
Each worker records normalized host capabilities alongside its exact node
manifest. Missing or mismatched capabilities invalidate the evidence.
ARM64 includes Linux aarch64 for extended root dispatch. The mixed-adic
terminal shortcut requires macOS ARM64. Other hosts check the fallback
against the same answers. Missing required extensions and unexpected skips
still fail verification.

Merged `all.xml` records `parallel-plan-release` and the authoritative
collection order. The completion summary binds every worker's exact assignment,
timing, JUnit and exit outcome to the same revision. Failed, skipped, duplicated,
missing or timed-out work invalidates the run. Selected worker plans use
`parallel-plan-selected`. Serial reproduction retains its serial mode labels.
Validate a completed acceptance run with
`python -m devtools.checks.test_run_evidence PATH/all.xml`. Add
`--serial-baseline` when validating JUnit from a baseline run with `--acceptance`.

Mypy checks retained authored Python in production, tests and developer tools.
`src` is the explicit production import base; regular package initializers give
developer modules unique identities. No shell `MYPYPATH`, `PYTHONPATH` or runtime
`sys.path` modification is required. Invoke developer tools with `python -m` and
their canonical module name, not by executing a file path.

Source discovery covers tracked and nonignored working-tree files outside
generated directories. Python, Python stubs, Isabelle theories, ML, C++ sources
and headers, and Isabelle `ROOT` and `ROOTS` files share a limit of 1,000 physical
lines. The AST call graph
checks Python implementation files for statically resolvable direct and mutual
recursion. Dynamic dispatch can fall outside the call graph. Formatting is not
compressed to evade the line limit.

Historical evidence keeps its original source attribution and limits. It cannot
certify the current commit.

## Reproducible release commands

Use `python -m devtools.checks.release --suite SUITE`, choosing `quality`, `unit`,
`proofs`, `p0`, `exhaustive`, `all` or `serial-baseline`. An optional
`--output-dir PATH` must be a fresh directory.
The authoritative limits live in
[`validation_policy.py`](../devtools/checks/validation_policy.py).

| Run | Wall-clock ceiling | Aggregate process-tree memory |
| --- | --- | --- |
| Individual Python test, including fixtures and teardown | 60 seconds | 4 GiB |
| Python test selection or full Python test plan | 300 seconds; each test still 60 seconds | 4 GiB |
| Standalone Python validation or probe command | 60 seconds | 4 GiB |
| Each Isabelle session | 300 seconds | 6 GiB across the build tree |
| Isabelle version or session-inventory probe | 300 seconds | 6 GiB across the build tree |

A single explicit test-node selection has a 60-second outer deadline, including
when `exhaustive` runs it through a worker plan. Other Python selections have
the suite deadline above. Collection and initialization count toward the outer
deadline, and a worker plan shares it across all phases. Release quality,
packaging, and Isabelle each have their own guarded stages.
The pinned `pytest-timeout` plugin uses thread termination with debugger suppression
disabled; an interrupted report is incomplete evidence. Nested commands inherit the
remaining deadline. Timeout markers, environment overrides and competing settings
are rejected. Short watchdog-test inputs do not alter this policy. Existing
workload latency assertions remain measured assertions; they do not install
separate signal alarms or reset the test deadline.

Isabelle uses four prover threads, `parallel_proofs=1`, `timeout_scale=1`, and one
building session (`-j 1`). Its process guard measures the whole build tree against
the 6 GiB cap above. Separately, Java has a 1-GiB maximum heap and Poly/ML has a
4-GiB maximum heap.
One dependency-aware build applies the native 300-second timeout to each session.
The process guard also times each inventory-admitted session from its build-start
event, so delayed native cancellation cannot use the orchestration allowance.
Repeated start events do not reset that clock. Timeout evidence names the session
and records descendant cleanup; interrupted or incomplete builds are failures.
Run standalone Isabelle experiments through `devtools.checks.process_guard` too.
On Linux the guard uses a dedicated subreaper for Isabelle. It keeps and
reaps workers that start a new process group or lose their original parent
between memory samples. The guard confirms cleanup only after it has received
the reaper's completion status.
The outer orchestration fail-safe is `300 × (dependency-session count + 1)`,
using Isabelle’s native graph including installed session dependencies; it never extends a session deadline. Select sessions with repeated
`--session SESSION`, or omit them for the aggregate build. Reused heaps are reported
separately from rebuilt sessions and do not demonstrate cold-build performance.

The [Comma_Source_Cycle_Release session](../proofs/isabelle/families/comma/source_cycle/ROOT)
registers the [theory of the same name](../proofs/isabelle/families/comma/source_cycle/release/comma_source_cycle_release/Comma_Source_Cycle_Release.thy).
Its theorem `comma_source_cycle_release_checked` establishes the unique
source-20 stream, global safety and writer contract. The source-cycle v4
export supplies the production certificate.

Run the proof, export comparison and installed-wheel checks with
`python -m devtools.checks.release --comma-stage release`, as described in the
[Comma release gate](../devtools/cutovers/README.md). The optional
[`Comma_Bounded_Decade_Regression`](../proofs/isabelle/families/comma/bounded_decade/ROOT) and
[`Comma_Bounded_Decade_Regression_Level2`](../proofs/isabelle/families/comma/bounded_decade/ROOT) sessions check bounded decade
occurrences independently of the production release dependency graph.
Comma's legacy audits and bounded decade regressions remain registered but are
not default proof roots. Run them explicitly with `--suite proofs --session SESSION`.

The optional
[Comma CRT summary](../proofs/isabelle/families/comma/audit/comma_crt_all_representatives/Comma_CRT_All_Representatives.thy)
checks source control, ordered recurrence, and complete coverage of the 46
offset representatives. Generate its untrusted `control.xml` and `summary.xml`
proposals with `python -m devtools.experiments.comma.source_first_dag_receipts`
using the two output paths and `--format xml`. Place both files in
`comma-crt-shared-input` under the directory supplied to `--isabelle-cache`.
Select `Comma_CRT_All_Representatives` in the guarded proof command. The
summary gives the crossing count and terminal event. Physical writer weight
has its own checked source path.

The fixed ten-column staircase decoder stores a checkpoint every 4,000 physical
ticks plus the half-orbit endpoint. It verifies the packaged data digest and
replays at most 2,000 phase-tagged carry steps from the nearest checkpoint.
Missing or altered data refuse this route, leaving the existing open-seam
fallback available. The decoder applies only after the existing staircase
source admission; its table does not certify a physical inlet or seam.
Regenerate the table by compiling the tracked
[`generate_staircase_checkpoints.cpp`](../devtools/verification/generate_staircase_checkpoints.cpp)
and passing its output path as the only argument. Compare the resulting file
byte for byte with `src/number_compiler/kernels/staircase_ring_checkpoints_v1.bin`.
Its 49,495 bytes cover the checked finite orbit, not arbitrary digit rings.

The optional `Comma_CRT_Ordered_Real_Future` audit checks a pair of source
contexts whose current outcomes agree and whose ordered successor classes
differ. Generate its untrusted XML components with
`python -m devtools.experiments.comma.source_structural_receipts`, passing an
existing `comma-head-source-input` directory under the same proof cache.
The audit checks the two contexts and rejects swapped slots.
The aggregate release still checks the source-cycle and packed-entry proof
dependencies and both packaged Comma exports.

Development runs allow dirty work and record Git HEAD, tree object, object format
and dirty status. They cannot certify a commit or supply reusable release evidence.
`--acceptance` requires clean committed source and uses one isolated detached Git
worktree for the selected run, checking Git cleanliness before and after execution.
The runner never stages, commits or discards user work. Generated output stays
ignored and separate. Changed acceptance sources invalidate the evidence.
Keep separate writable Isabelle homes for landing and research. The first clean
admission reserves a cache for its lane. A full `proof-release` reserves the
landing lane automatically. Use `--landing-cache` on its preflight and bounded
dependency builds. Omit the flag and select a different directory for research,
even if both branches use the same session names. Never hardlink writable
heap or session database files between caches.

For repeated proof acceptance runs, `--isabelle-cache` can name an exclusive
directory outside the repository. The runner uses a stable detached checkout
path and a dedicated Isabelle home there, while Isabelle checks heap freshness
against the current sources and dependencies. A run whose checkout or process
cleanup cannot be confirmed leaves the cache unavailable for reuse until its
state has been inspected. The cache does not change the acceptance requirements.
To inspect freshness without building proofs, use `python -m devtools.checks.release
--suite proof-preflight --acceptance --isabelle-cache PATH --session SESSION`.
Omit `--session` to inspect the registered release selection. `needs_build` groups
missing and stale results; it does not establish which condition applies. This
diagnostic never certifies proofs or exports and cannot replace release evidence.
No recursive source fingerprint, inode snapshot or filesystem watcher substitutes
for Git. Artifact integrity checksums and Isabelle dependency checking remain valid.
Developer code locates proofs through `devtools.paths.isabelle_root()`.
Registration discovery follows `ROOTS` through the shared Isabelle registry;
session paths are relative to the common proof root. Moving a session does not
change its deadline or reset the enclosing process budget. Nested registrations
are subject to the same option checks as the former single `ROOT` file.

Runtime release checks live with their actual family under `tests/sequences/`,
shared runtime checks under `tests/hashlife/` or `tests/validation/runtime/`,
and compiler-facing checks under `tests/api/`. Expensive runtime checks retain
`validation` membership. A runtime assertion is not a proof merely because it
was historically stored under `tests/validation/proofs/`.
[`release.P0`](../devtools/checks/release.py) is the canonical explicit selection;
moving a test requires preserving its selected instances and recording its old
and new node IDs. Shared publication/replay assertions live in
[`source_image_assertions.py`](../tests/support/source_image_assertions.py).

The cross-family source-image benchmark is
`python -m devtools.benchmarks.source_image_runtime_audit`. It checks exact
outputs, replay and accounting; its name does not claim a bisimulation proof.
Collatz compiles powers from the checked one-step primitive and uses the shared
tile executor for observations. The four-step port equations serve as a
developer-side arithmetic oracle.

Scaffold a Sunday-start topic with `python -m devtools.checks.sprint_scaffold --week-start YYYY-MM-DD --topic TOPIC --title TITLE`. The tool registers the topic and regenerates weekly topic links/counts without replacing authored topic content. Run it again with `--check` to verify generated navigation.

## Shared audit and arithmetic owners

- Python architecture checks use the AST helpers in
  [`dependency_graph.py`](../devtools/checks/dependency_graph.py). Comments and
  incidental string literals are not evidence of imports or runtime dispatch.
  Literal lazy-export tables and import-loader calls are inspected explicitly;
  aliases retain their original targets, and an unknown dynamic router target
  cannot pass the executor boundary gate.
- The Isabelle inventory uses
  [`isabelle_syntax.py`](../devtools/checks/isabelle_syntax.py) for its supported
  source syntax. This is a conservative navigation reader, not Isabelle's
  elaborated AST or proof checker. The
  [`registration reader`](../devtools/checks/isabelle_registry.py) discovers all
  `ROOT` files through `ROOTS`, checks the combined session graph and rejects
  hidden registrations and path escapes. Builds and oracle checks remain required.
- [`isabelle_source_analysis.py`](../devtools/checks/isabelle_source_analysis.py)
  inventories supported declarations and reports nontrivial structural duplicate
  candidates and declarations without observed incoming references. Argument
  order, literals, operators and external names remain significant. These are
  review findings: exported facts, automation attributes, ML antiquotations and
  dynamic extensions prevent a lexical reader from proving a theorem unused.
  Unsupported syntax is reported explicitly. The adversarial parser tests cover
  scope, shadowing, quoted fake commands and cross-file references; a shared
  `by simp` proof script alone is not duplicate mathematical logic.
  ML diagnostic strings do not count as declaration uses. HOL quoted terms
  and executable ML antiquotations do. Dynamic lookup and exported facts
  remain review candidates, never permission for automatic deletion.
- F2 and F5 transports share the radix-exponent decomposition in
  [`affine_transport.py`](../src/number_compiler/arithmetic/polynomials/affine_transport.py).
  Their annihilation, coefficient and coordinate laws remain distinct.
- Dyadic reuse resolves sealed scheduler publications before sharing complete
  effects. Equal integer indices, Boolean/numeric aliases and equal F5
  observations cannot substitute for source/action authority.
- Symbolic F5 result memos retain arena-bound handles and charge exponent
  metadata. Capacity growth evicts memo entries; it does not discard the shared
  expression DAG or authorize a source image.

The unused Collatz target-seam interner and the `RuntimeInputCellID` alias module
were removed. Independent clock-law coverage lives with the inverse-three clock
tests; higher summaries use the existing `SourceCellID` directly. Small shared
helpers with live consumers are retained when merging would introduce circular
imports or mix different semantic contracts.

## Execution and proof ownership

Count proof failures by goal and hypotheses across commits. After three
failures, record the exact obligation and assumptions, then change the
proof decomposition, induction or type bridge before retrying. On a fourth
failure, report the unmet side condition and give the slot to an independent
checked foundation. Keep each receipt with its original revision.

For a powered route, compare composition with a small literal oracle and
bound actual registry work. Exercise fallback and the first intermediate budget
refusal separately. An admitted seed-one base-six request must execute no
chronological steps.

Production `arithmetic` owns parameterized mathematical laws, `hashlife` owns
generic scheduler/application machinery, and `resources` owns accounting and
lifetimes. Those layers must not import `sequences`, including through local or
type-only imports. Family adapters supply recurrence parameters, source admission
and family observations to the shared contracts. There is one `TileScheduler`;
moving a family adapter does not introduce an executor or alter semantic IDs.

Collatz and reverse/add group their implementation and family tests under
`admission`, `carry_boundary`, and `execution`. Admission checks the source
and its certificates. Carry and boundary modules define the actions on that
source. Execution schedules the actions and publishes results. Their test
fixtures live under each family's `support` directory.

Family research commands and their reference data live under
`devtools/experiments/<family>`. Shared verification code covers controls used
across families. Family metric views live beside the code that reports them.
The ledger, metric schema, and inventory aggregation remain shared. For
example, the runtime and result inventory validators both check retained
reverse-bound output summaries, while the reverse/add family registers its
source-payload checks with the ledger.

Isabelle sources are grouped under `shared/<domain>/<session>`,
`families/<family>/<session>` and `integration/<contract>/<session>`. Each session
has one directory and keeps its declared name and native timeout. Shared theories
do not import families; family-to-family bridges belong to integration owners.
Generic carry/borrow equations are shared only when their hypotheses and transported
phase conventions agree. Family safety, recurrence and source-admission statements
remain with their family. Comma has distinct `source_cycle`, `bounded_decade`,
and `shared` registrations. Its `audit` directory owns standalone checks.
The two bounded regressions and their B32 dependencies are outside the
production source-cycle closure.

Tests follow the mathematical or runtime owner. Migration records must map moved
assertions and proof claims to their retained owner. Directory relocation cannot
turn an existing failed constructor gate into a pass or make an audit theorem a
production refinement. Lexical duplicate and unused-theorem findings require
review of exports, automation attributes and dynamic ML references before deletion.
Audit sessions live under their owner's `audit/` directory. Release theories,
sessions and ML resources cannot depend on those audit-only implementations.
The shared inventory checks those edges across all registrations discovered by
the top-level `ROOTS`.

Research pages retain definitions, theorem assumptions, counterexamples and
links to their source owners. Put implementation changes, cache/accounting
mechanics, benchmark receipts and dated failed or passing tests in the owning
sprint record. The release page summarizes current gates by linking to that
record; research prose must not maintain another current-status table. Preserve
historical evidence in its dated record instead of presenting it as a current
failure or silently relabeling it as current acceptance.

## Resource-controlled diagnostics

Install the optional sampling profiler with `python -m pip install -e '.[profile]'`.
The development environment uses Pyinstrument 5.1.3; runtime installations
remain dependency-free. Use the standard-library `cProfile`/`pstats` for exact
call counts and `tracemalloc` for focused allocation investigations. Sampling
profiles are useful for hot paths; uninstrumented runs remain the latency
baseline.

```bash
python -m devtools.checks.release --suite unit \
  --select tests/sequences/collatz/execution/test_source_image_runtime.py --profile
```

The runner writes the profile beside its guarded timing and outcome records.
Sampling or CLI profiling must likewise run inside an existing guarded probe;
direct profiler commands are not an alternative validation launcher. Capture
successful output and the unprofiled exit status as well as the profile: `cProfile`'s
module runner can swallow `SystemExit`, so its zero exit status does not prove
the CLI completed the request. The sampling CLI preserves that status in the
checked environment. A fast budget refusal is not a performance improvement.
Use the existing `devtools.benchmarks.pytest_timing` plugin for separate
collection/setup/call/teardown evidence. Never share warmed production caches
between independent tests to improve timings.

Guarded Isabelle runs record coarse checkpoints for instrumented sessions by
default. Timeout summaries retain the last completed scope and the innermost
active scope observed before termination. The `active_semantic` and
`last_semantic_completed` fields retain the enclosing constructor, guarded-row,
dyadic-level, b32-closure, future, or writer scope when detailed tactic scopes
are nested inside it. `last_semantic_completed_by_stage` records each stage's
most recent observed duration. Durations use guard observation times, so scopes
observed in the same poll can report zero. Set `NUMBER_COMPILER_PROOF_PROGRESS=off`
and leave `ISABELLE_PROOF_PROFILE_LOG` unset for an uninstrumented comparison.
Set `NUMBER_COMPILER_PROOF_PROGRESS=detailed` to include detailed timings.
These settings leave the per-session proof budget and acceptance checks unchanged.

Run checks through the shared release runner. Standalone probes use the
same process guard and fixed 60-second / 4-GiB policy; no custom timeout flags are
needed. Partial selections remain diagnostic and cannot establish a full-suite pass.
The guard retains at most 8 MiB of command output.
Memory sampling is not a hard allocation cap and can miss peaks between
samples. macOS measurement uses `proc_pid_rusage` physical footprint, because
RSS alone omits compressed/swapped memory. Linux uses RSS plus swap, with that
different measurement explicitly identified in the report.
Summing Linux RSS may count shared resident pages more than once. Missing memory
samples are reported as unavailable, never zero-byte peak evidence. Output is
drained through a bounded pipe and the log never exceeds its cap; reported
output bytes count bytes observed before the writer is stopped.

The guard owns and cleans up its process group, including surviving children
after the leader exits. Guarded macOS Isabelle builds authenticate local sessions
created by Isabelle's bundled Bash process helper before the worker executes its
script. An anchor in each authenticated group keeps its identity available for
memory accounting and cleanup if the leader exits. A missing registration or
unconfirmed cleanup fails the run. Custom detachment and remote work require
their own supervision.

Diagnostic children must not detach into new groups.
This is supervision of cooperative developer commands, not a sandbox capable
of preventing `setsid`/`setpgid` escapes. Detached or externally killed workers
require a separate process audit. A leader that leaves live group members is
reported as `descendants_retired`, not a successfully completed command.
No user-space watchdog can guarantee cleanup if the watchdog itself is killed
with SIGKILL or the machine stops; check for survivors in those cases. A tool
returning a running session is a yield, not a timeout. Keep tracking that
session to completion, or terminate the guard so its cleanup runs.

These controls contain the memory incident recorded in the [September 7–13 retrospective sprint](sprints/history/2026-09-07--2026-09-13/README.md); they do not make the
affected wide-port decision-DAG algorithm acceptable. Large failing probes stay
paused until the construction path is bounded. Guard failures are incomplete
evidence, and application allocation budgets remain independently enforced.

Use `python -m devtools.checks.package_release --output-dir PATH` for a clean staged wheel build and installed-distribution verification. Replace `PATH` with a fresh output directory. The tool stages current source in a fresh directory, builds the wheel in isolation, and exercises the installed CLI and kernel admission outside the checkout. Package identity comes from current project metadata.

Use `python -m devtools.checks.release --comma-stage source` for the source certificate,
or substitute `kernel`, `export`, or `installed` to check the corresponding
release boundary. The kernel and export stages require a clean checkout and
check the symbolic release ownership before building. The export stage compares
the guarded native export with the packaged source asset. The installed stage
builds a fresh wheel through the normal package check. Use `--comma-stage release`
to run the ownership audit, kernel build, export comparison, and fresh wheel
checks against one clean commit. Each run records
wall time and peak memory with the standard limits. Add `--profile` to collect
the available detailed native work counters.

Run the complete release lanes independently with:

```sh
python -m devtools.checks.release --suite python --acceptance
python -m devtools.checks.release --suite proof-release --acceptance
python -m devtools.checks.release --suite join --acceptance \
  --python-receipt results/runs/PYTHON_RUN \
  --proof-receipt results/runs/PROOF_RUN
```

For a long Python suite, add `--bounded-shards` to the Python command. It
runs all unit tests under one 300-second watchdog, including collection.
It then runs validation and ordinary exhaustive tests in separate groups under
120-second watchdogs. Explicit-only sweeps stay in the exhaustive command.
The 60-second limit on each test still applies. Use `--timings` with a prior
run directory to guide grouping. Timings never select which tests run.
The runner checks every group against the collection and both installed wheels
before issuing a receipt. Missing groups or unconfirmed cleanup block the join.
A diagnostic coverage report alone cannot be joined.

The Python lane runs quality and the full guarded pytest selection, including
installed native and pure wheels and the serial partition. `--workers` controls
the worker plan. The proof lane builds the registered release roots and verifies
the packaged bytes against the checked exports. Either lane can run first.
Use `--expect-python 3.15.3` when reproducing a run with that exact interpreter.
The launcher checks this option before creating the acceptance checkout.
Join the two run directories printed by the standalone commands. The join
requires one current clean revision, both runner-issued local origins and
matching checked export bytes in the exact tested native and pure wheels.
The origin store assumes a trusted repository owner. The combined release
gate remains available through `--suite all --acceptance`.

Canonical probe entry points accept `--output-dir PATH`. Choose a fresh directory for every invocation. If you omit the option, the runner creates a unique local results directory. It writes the command, tool versions, schema, effective limits, source revision, and outcome alongside the reports. An interrupted or dirty run supplies diagnostic evidence. Keep raw results local and summarize the findings in the owning sprint topic.

For configurable current public-route comparisons, use `python -m devtools.benchmarks.public_query_comparison --family collatz --horizons 16 32 64 --trials 5 --modes cold warm bypass --bases 2 10 --position 0 --output-dir PATH`. The report retains warm priming and all CLI/point samples and measures exact agreement across the routes. Point positions must be valid at every requested horizon, including cycle values.

New evidence uses Git object identities and an explicit development/acceptance mode. Historical fingerprint evidence remains unchanged and cannot be upgraded to current acceptance evidence.

Summarize new benchmark evidence in the appropriate topic file under
`docs/sprints/week-of-YYYY-MM-DD/`, using the **Sunday** start date.
Canonical developer modules write raw evidence to fresh local paths; they do
not create another versioned microtask report.

### Documentation placement

- **Release status:** one current disposition per gate, a short remaining
  requirement and a link to its evidence owner. Do not copy run counts, timing
  tables, receipt lists or previous dispositions into this page.
- **Weekly sprints:** the owning topic records changes and the evidence needed
  to assess them. Keep the source identity, durable outcome, measurement scope
  and concise open obligations. Summarize the reason for an unresolved gate or
  a useful rejected approach. Keep machine paths, commands, run diagnostics,
  fixture setup and detailed counters with local evidence or executable tests.
  Record meaningful before/after comparisons once. Completed dated records
  describe their original checkout.
- **Research papers:** definitions, propositions, assumptions, proof sketches,
  counterexamples and open mathematical constructions. Link to sprint evidence
  and release status. Do not duplicate test tallies, operational failure logs or
  patch-by-patch implementation histories. A theorem's hypothesis or a genuine
  counterexample remains relevant even after an implementation bug is fixed.
- **Architecture and API guides:** current responsibilities and user-visible
  behavior. The proof index owns formal statements, assumptions and build
  references. The CLI and development guides own supported commands and
  execution limits.

Weeks run Sunday–Saturday. File a topic once in its completion week and state
its actual date range; keep the weekly index short. Use Git for prior versions
and ignored run artifacts for detailed diagnostics. Removing a superseded
summary does not require creating another history page or deleting raw evidence.
Externally supplied archived documents retain their original text.

Register maintained pages in [docs/catalog.toml](catalog.toml). Check links and headings with
`devtools.checks.docs_index` through the guarded validation runner after edits.
The check reads every tracked Markdown file and requires local link targets
to exist in Git. It also checks Markdown heading fragments. External URLs
are outside this offline check.
A documentation change cannot close a failing execution or proof gate.

Generated run payloads under `results/` are local or CI artifacts and are ignored
by Git. Commit reviewed weekly Markdown summaries under `docs/sprints/`; keep executable reproductions under `devtools` and independent oracles under `tests/support`;
keep console transcripts, JUnit XML, result JSON, profiles and caches out of
source control. Historical raw artifacts were removed during the September 11
cleanup. Paths in retained summaries describe local outputs, and their recorded
passes do not certify the current source. Generate and validate fresh evidence
before a release; the evidence requirements above remain unchanged. See the artifact retention policy below.

The shared runner writes `unit.phases.jsonl` with collection timing and each
test's setup, call and teardown timing, including after an interrupted run.
The file is created exclusively and flushed after each record. Its record allowance
scales with the selected item count, up to 65,536 records, with an 8 MiB byte cap.
A missing finish record means the run was interrupted; a truncation record
invalidates complete coverage claims. Use this trace to locate expensive tests,
then measure the serial baseline or matching worker plan without `--profile`. The timing
plugin caches no test runtime or proof result.

## Artifact retention policy

Generated test logs, JUnit XML, JSON measurements, guard reports, profiles,
databases and other run payloads are ignored here. They belong in local run
directories or CI artifact storage, not in Git. The September 11 cleanup removed
these files from the working tree; it did not rewrite existing Git history.

Reviewed Sunday-start `docs/sprints/week-of-YYYY-MM-DD/` indexes and topic files,
and cross-week retrospectives under `docs/sprints/history/`, are versioned.
All payloads beneath `results/` are local or CI artifacts. See the [sprint index](index.md#sprint-history-and-provenance).
Run-local Markdown reports and Python scripts are ignored
alongside JSON, logs and profiles; there are no extension-wide exceptions.
Already tracked artifacts must be explicitly untracked because `.gitignore`
does not remove them from Git's index. Reproduction tools live under `devtools`, and bounded independent test oracles under `tests/support`.
Historical summaries record what a particular run observed. Their raw artifact
paths describe local outputs and are not downloadable evidence in this checkout.
Historical fingerprints and reported passes do not certify a later source tree.

Generate fresh evidence with canonical `devtools` commands. Comparisons may
require a separately measured baseline. Preserve the fresh run directory
locally while reviewing a result. Keep conclusions, limitations and source
provenance in the reviewed summary.

To recover disk space from an inactive run, first save a bytecode inventory
outside that run. The tool selects Python bytecode only when the corresponding
source still exists and leaves run evidence and installed packages in place.

```sh
python -m devtools.checks.run_retention RUN_NAME > /tmp/number-compiler-retention.json
python -m devtools.checks.run_retention RUN_NAME --apply /tmp/number-compiler-retention.json
```

Application requires an unchanged inventory and checks running manifests.
Both retention tools inspect the current user's arguments, working directories
and open files. They use `ps` and `lsof` with the Darwin process APIs on macOS,
or `ps` and procfs on Linux. If process evidence is unavailable, apply refuses
to remove files. Review the listed paths before applying either plan.

Local development runs bind their owner PID, process start token and run name
to a locked directory inode. Retention can classify an unfinished run as
interrupted after the owner exits and the lease is free. A reused PID stays
protected. For older local Mac runs without owner metadata, the run directory
and manifest must both predate the current boot, including their last writes.
The original receipt remains unchanged. The bytecode review records its hash
and the interruption reason. Neither classification supplies successful
acceptance or overrides the independent live-path check.

An inactive source-only copy under `results/` can be classified against a full
Git commit with `python -m devtools.maintenance.artifact_retention
--verify-source-copy results/PATH --source-commit FULL_COMMIT`. The check rejects
missing, modified, untracked and nonregular entries, referenced paths and active
processes. The enclosing completed run must carry matching clean before/after
Git provenance for that commit. For explicit compact retirement, pass `--compact-source-copy results/PATH
--source-commit FULL_COMMIT --manifest /external/source-copy.json`. The tool
pins the commit under `refs/retention/source/`, writes and verifies the external
manifest, and rechecks the exact tree, references and live processes before
removing the copy. Restore its content from the pinned commit with `git archive`;
the manifest records its paths and original metadata. Keep the manifest and Git
pin. Unique receipts or any other untracked contents prevent classification.
Preserve compact receipts for reproducible products. Keep explicitly designated
release artifacts, live publishing inputs and any unique sources without a
verified recovery path. A build product alone does not establish acceptance.

A separate compact operation can retire only a wheel-identical installed
`number_compiler` package tree from a finished, failed, nonreusable historical
run. It retains the wheel, interpreter, environment and original receipts; it
does not archive the disposable package copy. Every installed source must match
the retained wheel, and bytecode must be accepted by the existing run-retention
owner. Unknown files, unaccounted empty directories, links, current-source or
accepted runs, missing artifacts, active processes and references block the plan.

```sh
python -m devtools.maintenance.installed_payload_retirement \
  --plan "$PWD/results/runs/RUN/package-pure/checks/package_release/installed/environment/lib/python3.15/site-packages/number_compiler" \
  --receipt /outside/retirement-review.json
# Review source, toolchain, environment, wheel, payload and dependency hashes.
python -m devtools.maintenance.installed_payload_retirement \
  --apply /outside/retirement-review.json \
  --completion /outside/retirement-complete.json
```

The read-only review binds the source commit and tree, lock blobs, command and
status, toolchain, installed interpreter, wheel, original receipt dependencies
and payload tree. Unrelated unavailable links are retained with exact link
text and lstat metadata; links overlapping the candidate are protected. Apply
holds the run lock, repeats process and reference checks,
pins the source commit and checks each file before unlinking. Both records are
historical only, not valid acceptance. External stores outside this repository
may have references the scan cannot discover and must be reconciled separately.
When the review lists unscanned external directories, apply requires
`--acknowledge-external-references` after each listed directory is reconciled;
the completion record captures that acknowledgement.
A later plan may target only the sibling `site-packages/pip` copy, after the
package retirement completed. Supply `--prior-review`, `--prior-completion`, and
`--prior-index` with their immutable external records. The plan binds those
records, the retained source pin, interpreter, original wheel and environment,
and checks pip against that interpreter's bundled ensurepip wheel and installed
RECORD. Unknown content blocks retirement. The pip distribution metadata,
launchers, configuration, interpreter, wheels and records remain in place;
this does not retire or reproduce the whole environment.

A failed historical pure wheel may be reviewed separately after its installed
package copy has been retired. Supply the completed prior review and completion,
a retained offline rebuild and its recipe report:

```sh
python -m devtools.maintenance.installed_payload_retirement \
  --plan "$PWD/results/runs/RUN/package-pure/checks/package_release/number_compiler-0.60.0-py3-none-any.whl" \
  --recovery /outside/rebuild.json --rebuilt /outside/rebuilt-py3-none-any.whl \
  --prior-review /outside/installed-review.json --prior-completion /outside/installed-completion.json \
  --receipt /outside/wheel-review.json
```

The recovery report must include `dependency_artifacts`, a mapping from each
reported `name-version` to its retained absolute wheel path, and `smoke_stdout`,
the retained absolute path of the smoke command's JSON output. The review checks
the actual dependency wheel hashes and metadata against the pinned source and
historical tool versions, and checks the smoke output against its recorded hash
and result. It independently validates each wheel's exhaustive RECORD and compares every
archive member's name, length, content hash, file type and executable bits. It
also binds the rebuild, reported recipe, original receipt, source pin and
current references. Apply uses the same `--apply` and `--completion`
interface and repeats those checks. Functional member equality is distinct from
byte-identical wheel recovery; neither the historical receipt nor this review
establishes current acceptance. For a completed failed historical pure-wheel replay, a subsequent
review can retire the generated rebuild after the original wheel retirement is
complete. Pass the rebuilt wheel as `--plan`, the containing archive root as
`--recovery`, and the completed wheel review and completion as `--prior-review`
and `--prior-completion`. The review scans the archive without following links,
rejects candidate aliases and references to the wheel, rechecks live process
use, the source pin, current recipe inputs, smoke, and the member digest. Apply
repeats those checks. Reconcile every listed unrelated unavailable or external
link and digest-only reference before passing `--acknowledge-external-references`;
that acknowledgement never overrides a candidate reference. The scan reads
the entire archive; inaccessible entries block retirement.
Keep the new replay review and completion outside the scanned archive. The
review streams actionable link and digest references to a sibling immutable
`.inventory.jsonl` file and binds its hash; inspect and retain that file.
Retain the original review, its completion, the replay report, smoke and the
compact replay review and completion. Verify the compact evidence later with
`--verify-replay REVIEW --completion COMPLETION`; this does not need either
wheel and never establishes current acceptance. Future reuse requires a fresh
rebuild and validation; the original wheel bytes are not reconstructed.
After a completed replay retirement, `--verify-replay REPLAY-REVIEW
--completion REPLAY-COMPLETION --receipt COMPACT-INDEX` checks the complete
history and streamed inventory and writes a compact immutable index. Verify the
compact index with `--verify-replay COMPACT-INDEX --completion
REPLAY-COMPLETION`; it never grants current acceptance. The index retains the
original review and inventory hashes, relation counts, source/lock identities,
member digest and required smoke and completion bindings.

A separate `--plan BULKY-RECORD --recovery ARCHIVE --prior-review
COMPACT-INDEX --receipt PREDETERMINED-REVIEW` may review either the original
functional review or the streamed inventory. The index specifies each exact
review and completion destination. The candidate-scoped scan checks aliases,
references and live processes, streams unresolved references for reconciliation,
and refuses direct consumers. Apply uses the existing `--apply` interface and
requires acknowledgement for unresolved external references. Each removal
requires its own completed record; a missing bulky record without that record
invalidates compact verification. Retain the compact index, both replay
completion records, recovery report, smoke, and any compact-retirement reviews
and completions. No wheel or source receipt becomes a live acceptance.

A missing, empty or unreadable completion record means the operation did not
finish. Retain the review and investigate the remaining originals. A future
acceptance requires the current installation and wheel. Rebuild from the
pinned source and repeat validation if the original product is unavailable.

For unique historical material, the optional archive workflow inventories
ignored `results/` without deleting anything. Save its plan and archive outside
the checkout. Run it separately from validation and release commands.

```sh
python -m devtools.maintenance.artifact_retention --plan /external/retention-plan.json
# Review every unit's keep reasons, file hashes and byte counts in the plan.
python -m devtools.maintenance.artifact_retention --apply /external/retention-plan.json --archive /external/retired-results.tar.gz
```

The archive excludes current, release, Isabelle, export and certificate roots.
It leaves wheel and distribution roots and units containing wheels, environment
markers, bytecode or recognized build markers in place for separate review.
The keep rules protect those units against removal by an archive plan. They also preserve references in tracked source or documentation,
current-source runs, runs with active or unreadable manifests, and paths used
by live local processes. They keep the latest attempted and successful receipt
for each evidence filename and proof or release command class, including each
Comma release stage. Older copies remain recoverable in the archive. A saved
plan cannot override these rules.

Application rejects tracked payloads and symlinked output roots, rechecks
the entire inventory, and verifies
every archived payload, link and permission before retirement. It checks the
inventory and activity again after archiving. Changed content, new activity or
unavailable process inspection stops removal. An interruption during removal can
leave partial retirement. The complete verified archive and plan remain the
recovery source. Keep both, including the archive checksum, until the retired
evidence is no longer needed. Inspect archive members before restoring selected
files into an empty staging directory. Compare their SHA-256 hashes with the plan
before copying them back, and preserve any newer outputs.

This retention policy does not change release gates. Full release evidence must
still be generated and checked against the current source, using the existing
process guard and test-run evidence checks. A summary alone cannot satisfy those
checks. See [development guidance](development.md).

Fixtures and required kernel assets belong beside their source owners outside
this output directory. JSON and XML are not globally ignored: legitimate inputs
remain reviewable.

### Operational checks for release tooling

Changes to the runner, Linux launcher or evidence cleanup require a fault
test through the actual CLI in disposable scratch. Use a clean independent
Git repository pinned to the candidate. Commit a broken proof declaration
there and verify that the proof index rejects it before typing, native
checks, wheels or Isabelle start. Repeat with an expired child deadline.
Record elapsed time, cleanup confirmation and the absence of leftover
checkouts. A missing retirement confirmation must quarantine the lease.

For the Linux smoke use `python -m devtools.checks.release linux-smoke --help`.

A successful Linux smoke records its original guard, guest retirement and
artifact identity in the private receipt store. To recheck that evidence,
add `--verify-reuse RUN --native-wheel NATIVE --pure-wheel PURE` to the same
smoke command. Supply the original absolute run directory and the candidate
Linux wheel files. This mode prints the original commit and input digest and
does not launch a guest or issue a new release seal. It requires a clean,
matching tree or an eligible documentation change, matching tools, environment, image, daemon, lease,
wheelhouse and both installed wheel digests. Older runs without an origin
and any mismatches fail closed. Run the normal smoke for changed inputs.

For an edit confined to existing archive Markdown, the development guide,
the documentation catalog or index, or edits and additions to dated sprint
Markdown, use `--suite join --acceptance --document-only` with the original
`--python-receipt`, `--proof-receipt`, landing `--isabelle-cache` and
`--isabelle` executable. The original lanes must cover the same revision,
with no inherited test groups. This checks the current documentation,
repository policy and proof cache, then revalidates the original artifacts,
toolchain and wheel exports. A stale session or changed input requires fresh
acceptance. Verify the Linux smoke separately before landing.

Test a failing guest and verify container retirement before reuse. Record
the file count and bytes of promoted evidence, reject extra clones, virtual
environments and caches, then verify relocation with the originals absent.
The compact archive accepts at most 16,384 distinct objects, 256 MiB per
object and 2 GiB total before compression. Verify a real successful join
against the same clean revision before landing.

### Rechecking a scoped native integration

Use `devtools.checks.native_integration_receipt` under the command guard with
`--base` and `--commit` set to full Git IDs, `--receipt` pointing to the
review index one directory below its evidence root, and `--digest` from the
independent review record. The reviewer must first check the actual changed
paths, compiler transcript, scoped typing, policy, unit and native quality
results and both installed wheel roles. Keep that SHA-256 separately from the
evidence being checked. A digest supplied by the evidence itself cannot
authenticate a review.

This command replays the reviewed evidence inventory against Git and its
pinned artifact bytes. Its scope is limited to the shared reversal build,
local C++ kernel and associated controls. It neither approves new test
semantics nor issues release certification. Substantive Isabelle changes
still require their own affected-session checks.
