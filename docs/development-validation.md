# Validation and execution policy

[Commit subjects](#commit-subjects) · [Source policy](#executable-source-policy) · [Test suites](#unit-and-exhaustive-validation-suites) · [Release commands](#reproducible-release-commands) · [Diagnostics](#resource-controlled-diagnostics)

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

To opt in to the shared Git hooks, initialize the pinned `verified_tooling`
submodule in each worktree, then install once per clone. Linked worktrees
share the hook directory. The installer preserves existing hooks, including
earlier versions, and refuses a custom hooks directory or symlink. Review
and resolve conflicts before installation.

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

For an audit, record the published commit, tree and declared scope. Derive
eligibility from that Git inventory and the applicable typed AST and import
owners. A path on a retired or unrelated branch has no bearing on eligibility.
Record eligible, examined, excluded and deferred counts and explain each gap.
Listing a file does not establish examination. Missing coverage or material
exclusions make the result partial or blocked. Check that a current path
also found in retired history stays eligible and that omitting an eligible
file prevents a complete verdict. Keep changed-scope checks labeled as such.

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
Set `probe` to the script path. Use a fresh directory for the log and report.

```bash
evidence=$(mktemp -d)
python -m devtools.checks.process_guard --output "$evidence/probe.log" \
  --report "$evidence/probe.json" -- python -B "${probe:?set the probe path}"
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

For a multiplier border, check every possible interior carry. A digit resets
the outgoing carry exactly when `(m*d) mod b ≤ b−m`. There are
`b−m+gcd(m,b)` such digits. Test emitted digits separately since they still
depend on the inlet. Authenticate the seed and its trailing zeros before
reversal. Verify the coupled high and low borders, clock phase, minimum gap
and width change through entry and every return. Refuse unfunded or ambiguous
normalization. Compare each selected band with the direct recurrence.

For periodic rational sources, verify the phase and cyclic carry seam,
including zero versus an all-maximal block. Check invertibility separately
before claiming a bijection. For a marked real, bind the backward source,
width convention and proved horizon before reading digits. Continued fraction
readout may emit a coefficient only when the entire source bracket agrees.

Set `NUMBER_COMPILER_EXPERIMENTAL_MARKED_NATIVE=1` to cross-check eligible
finite and marked cuts with the installed fixed-width kernel. Each eligible
step reserves extra work before loading or calling the kernel, including
when the pure wheel has no extension. A mismatch fails the request. The
normal route needs no native module. Test both wheels with
`tests/validation/reversal/test_installed_marked_native.py`.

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

The shared runner writes `unit.phases.jsonl` with collection timing and each
test's setup, call and teardown timing, including after an interrupted run.
The file is created exclusively and flushed after each record. Its record allowance
scales with the selected item count, up to 65,536 records, with an 8 MiB byte cap.
A missing finish record means the run was interrupted; a truncation record
invalidates complete coverage claims. Use this trace to locate expensive tests,
then measure the serial baseline or matching worker plan without `--profile`. The timing
plugin caches no test runtime or proof result.
